/* ClinicSync - Drive sync engine for the clinic journal.
   Plain JS so it runs in the browser (window.ClinicSync) and in Node (module.exports) for tests.
   All Drive access goes through a client object with this interface:
     listFiles({name, mimeType, parent, props, trashed}) -> [{id,name,version,createdTime,trashed,appProperties,parents,mimeType}]
     getMeta(id)      -> {id,version,name,trashed,mimeType,appProperties,parents}
     readJson(id)     -> {body, etag}
     updateJson(id, data, etag) -> {id, version}   // must reject with status 412 when etag is stale
     createJson(name, data, {parents, props}) -> {id, version}
     createFolder(name, {parents, props}) -> {id}
     trash(id)        -> {}
     permissions(id)  -> [{type, role, deleted}]
   Errors are SyncError with .status (HTTP-like) or .network=true for connectivity failures. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.ClinicSync = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  // Fixed folder for all journal data. New folders get this name; a folder that was already
  // recognized is found by its stable tag/ID, never by name, so an existing folder is kept
  // as-is (never renamed, never duplicated) even if it carries an older name.
  const FOLDER = 'meeting-and-summary-management';
  const FOLDER_TAG = 'clinicSyncFolder';
  const WEEKLY = 'גיבויים שבועיים';
  const WEEKLY_TAG = 'clinicWeeklyFolder';
  const GN = 'therapy-practice-data.json';
  const BACKUP_OF = 'clinicBackupOf';
  const REV_OF = 'clinicRevOf';
  const REV_BASE = 'clinicRevBase';
  const RES_OF = 'clinicResolution';
  const WEEK_OF = 'clinicWeeklyOf';
  const FOLDER_MIME = 'application/vnd.google-apps.folder';
  const ROLLING = 5;                                   // rolling per-save backups kept
  const WKEEP = 30 * 24 * 60 * 60 * 1000;              // weekly copies kept 30 days

  class SyncError extends Error {
    constructor(message, opts) {
      super(message);
      opts = opts || {};
      this.status = opts.status || null;
      this.network = !!opts.network;
      this.code = opts.code || null;
    }
  }
  const problem = (message, opts) => new SyncError(message, opts);

  const record = x => !!x && typeof x === 'object' && !Array.isArray(x);
  function stable(x) {
    return Array.isArray(x) ? x.map(stable)
      : record(x) ? Object.fromEntries(Object.keys(x).sort().map(k => [k, stable(x[k])]))
      : x;
  }
  function synced(d) { const { key, gcid, notified, ts, driveWrite, ...data } = d; return data; }
  const signature = d => JSON.stringify(stable(synced(d)));
  const isEmpty = d => !((d.clients || []).length || (d.appts || []).length || Object.keys(d.sums || {}).length);
  const uid = () => (typeof crypto !== 'undefined' && crypto.randomUUID)
    ? crypto.randomUUID()
    : 'id' + Math.random().toString(36).slice(2) + Date.now().toString(36);
  const pad2 = n => String(n).padStart(2, '0');
  const stamp = t => { const d = new Date(t); return '' + d.getFullYear() + pad2(d.getMonth() + 1) + pad2(d.getDate()) + '-' + pad2(d.getHours()) + pad2(d.getMinutes()) + pad2(d.getSeconds()); };
  const weekId = d => { const t = new Date(d); t.setHours(0, 0, 0, 0); t.setDate(t.getDate() - t.getDay()); return t.getFullYear() + '-' + pad2(t.getMonth() + 1) + '-' + pad2(t.getDate()); };

  function makeMutex() {
    let chain = Promise.resolve();
    return fn => { const run = chain.then(fn, fn); chain = run.catch(() => {}); return run; };
  }

  function createEngine(opts) {
    const client = opts.client;
    const hooks = opts.hooks || {};
    const norm = opts.normalizeClients || (c => c);
    const mutex = makeMutex();
    const withLock = (name, fn) => {
      if (typeof navigator !== 'undefined' && navigator.locks) return navigator.locks.request(name, fn);
      return mutex(fn);
    };

    let linked = null;          // {folderId, fileId, version, tag}
    let busy = false;
    let state = { s: 'off', m: '' };
    let ctx = {};               // pending decision context (folders/files/remote)
    const subs = new Set();
    function emit(s, m, extra) { state = Object.assign({ s: s, m: m || '' }, extra || {}); subs.forEach(f => f(state)); }
    const subscribe = f => { subs.add(f); return () => subs.delete(f); };
    const getState = () => state;
    const getLinked = () => linked;
    const canSave = () => !busy && !!linked && (state.s === 'ok' || (state.s === 'err' && state.retryable === true));
    const blockUnknown = () => problem('לא ניתן לאמת את תיקיית היומן, את קובץ הנתונים או את הגרסאות שלו ב-Drive. לא נכתב דבר.');
    const displayError = e => /[א-ת]/.test(e?.message || '') ? e.message : 'לא ניתן להשלים את הבדיקה מול Google Drive. בדקו את החיבור וההרשאות. לא מופעל סנכרון.';

    const loadMeta = () => (hooks.loadMeta ? hooks.loadMeta() : null) || null;
    const persistMeta = () => { if (hooks.persistMeta && linked) hooks.persistMeta({ folderId: linked.folderId, fileId: linked.fileId, tag: linked.tag }); };

    function clinicData(d) {
      const clean = assertClinicData(d);
      return Object.assign({}, clean, { clients: norm(clean.clients) });
    }

    async function readMain(id) {
      const before = await client.getMeta(id);
      if (before.trashed) throw problem('קובץ היומן לא נמצא ב-Drive.', { status: 404 });
      const r = await client.readJson(id);
      const after = await client.getMeta(id);
      if (before.version !== after.version || after.name !== GN) throw problem('קובץ היומן השתנה בזמן הטעינה. התחברו מחדש.');
      return { etag: r.etag, version: after.version, data: clinicData(r.body), writeToken: r.body && r.body.driveWrite || null };
    }

    const findFolders = () => client.listFiles({ mimeType: FOLDER_MIME, props: { [FOLDER_TAG]: '1' }, trashed: false });

    async function checkPrivate(fileId) {
      const p = await client.permissions(fileId);
      if (p.length !== 1 || p[0].type !== 'user' || p[0].role !== 'owner' || p[0].deleted)
        throw problem('קובץ היומן אינו פרטי. לא בוצעה כתיבה.');
    }

    function onConflict(remote) {
      // Keep both versions: the remote stays untouched in Drive, the local stays on this device plus a safety copy.
      try { if (hooks.safetyCopy) hooks.safetyCopy(hooks.getLocal(), remote.data); } catch (e) {}
      linked = Object.assign({}, linked, { tag: signature(remote.data) }, remote.headRevId ? { headRevId: remote.headRevId } : {});
      ctx.lastRemote = remote.data;
      emit('conflict');
      return { conflict: true };
    }

    /* --- connect flow --- */

    async function start() {
      if (busy) return;
      busy = true;
      linked = null; ctx = {};
      emit('connecting');
      try {
        const meta = loadMeta();
        const folders = await findFolders();
        if (folders.length > 1) { ctx.folders = folders; emit('folderConflict', '', { folders: folders }); return; }
        if (folders.length === 1) {
          if (meta && meta.folderId && meta.folderId !== folders[0].id)
            throw problem('תיקיית הסנכרון שזוהתה אינה התיקייה שהייתה מחוברת. לא בוצע שינוי.');
          await proceedFolder(folders[0].id);
          return;
        }
        // No folder found. An empty listing is not proof there is no data: the user decides.
        const legacy = await client.listFiles({ name: GN, trashed: false });
        const legacyMeta = hooks.legacyMeta ? hooks.legacyMeta() : null;
        if (meta) throw blockUnknown();
        ctx.discoveredLegacyIds = legacy.map(x => x.id).sort();
        emit('folderDecision', '', { legacy: legacy.length > 0, hadPrevious: !!((meta && meta.folderId) || (legacyMeta && legacyMeta.id)) });
      } catch (e) { emit('err', displayError(e)); throw e; }
      finally { busy = false; }
    }

    async function proceedFolder(folderId, initialize = false) {
      emit('connecting');
      const fm = await client.getMeta(folderId);
      if (fm.trashed || fm.mimeType !== FOLDER_MIME) throw problem('התיקייה שנבחרה אינה זמינה ב-Drive.');
      const files = await client.listFiles({ name: GN, parent: folderId, trashed: false });
      if (files.length > 1) { ctx.files = files; ctx.folderId = folderId; emit('fileConflict', '', { files: files }); return; }
      if (files.length === 1) return linkExisting(folderId, files[0].id);
      if (!initialize) throw blockUnknown();
      // Only after explicit creation of a new folder: create the single main marker file, then the first revision from this device.
      const r = await client.createJson(GN, { format: 3, journal: 'therapy-practice', created: Date.now() }, { parents: [folderId] });
      if (!r.id || !r.version) throw problem('לא ניתן לאמת יצירת קובץ ב-Drive.');
      await linkExisting(folderId, r.id, { newlyCreated: true });
    }

    async function linkExisting(folderId, fileId, opts) {
      emit('connecting');
      const prior = loadMeta();
      if (prior && (prior.folderId !== folderId || prior.fileId !== fileId)) throw blockUnknown();
      await checkPrivate(folderId);
      await checkPrivate(fileId);
      const legacy = await client.readJson(fileId);
      const hasLegacyData = Array.isArray(legacy.body?.clients);
      if (hasLegacyData) clinicData(legacy.body);
      else if (legacy.body?.format !== 3 || legacy.body?.journal !== 'therapy-practice') throw blockUnknown();
      let revs = await listRevs(folderId, fileId);
      const dismissed0 = await loadDismissed(folderId, fileId);
      const totalRevisions = revs.length;
      revs = revs.filter(r => !dismissed0.has(r.id));
      if (!revs.length) {
        if (totalRevisions || dismissed0.size || (prior && !opts?.newlyCreated)) throw blockUnknown();
        // First run on this folder: seed an initial revision. A legacy main file that already
        // holds journal data is copied, never rewritten; the original stays untouched.
        if (!hasLegacyData && !opts?.newlyCreated) throw blockUnknown();
        const seedData = hasLegacyData ? clinicData(legacy.body) : hooks.getLocal();
        const local = hooks.getLocal();
        // First-use gate: linking a file that already holds data needs an explicit decision,
        // unless the user already approved it in this flow (folder-creation migration).
        if (hasLegacyData && !(opts && opts.preApproved)) {
          ctx.pendingLink = { folderId, fileId, tag: signature(seedData) };
          emit('linkDecision');
          return;
        }
        if (opts?.expectedTag !== undefined && opts.expectedTag !== signature(seedData)) throw blockUnknown();
        // A diverged non-empty local journal is never overwritten silently: keep both.
        if (!isEmpty(local) && signature(local) !== signature(seedData)) {
          linked = { folderId: folderId, fileId: fileId, headRevId: null, tag: signature(seedData) };
          ctx.seedPending = true;
          onConflict({ data: seedData });
          return;
        }
        const w = uid(), at = Date.now();
        const revId = await createRev(folderId, fileId, 'root', seedData, at, w);
        linked = { folderId: folderId, fileId: fileId, headRevId: revId, tag: signature(seedData) };
        persistMeta();
        if (signature(hooks.getLocal()) !== signature(seedData)) hooks.applyRemote(seedData);
        try { await weeklyMaintenance(fileId, folderId, seedData); } catch (e) { if (hooks.toast) hooks.toast('העותק השבועי נכשל: ' + (e.message || '')); }
        emit('ok');
        return;
      }
      const res = resolveHead(revs, dismissed0);
      if (res.fork) {
        linked = { folderId: folderId, fileId: fileId, headRevId: null, tag: null };
        emit('fork', '', { revisions: res.fork.map(r => ({ id: r.id, createdTime: r.createdTime })) });
        return;
      }
      const head = res.head;
      if (!head) throw blockUnknown();
      const remote = await readRev(head.id);
      const local = hooks.getLocal();
      const meta = loadMeta();
      const localTag = signature(local), remoteTag = signature(remote.data);
      linked = { folderId: folderId, fileId: fileId, headRevId: head.id, tag: remoteTag };
      const localInSync = localTag === remoteTag || (meta && meta.fileId === fileId && meta.tag === localTag);
      if (meta && meta.fileId === fileId && meta.tag === remoteTag && localTag !== remoteTag) {
        // Drive is still at our confirmed baseline. Keep the locally pending edit, then resume.
        emit('ok');
        return;
      }
      if ((!meta && !hooks.legacyMeta?.() && isEmpty(local)) || localInSync) {
        if (localTag !== remoteTag) hooks.applyRemote(remote.data);
        persistMeta();
        emit('ok');
        return;
      }
      // Local and remote both changed: keep both, the user resolves. Nothing is overwritten.
      onConflict({ headRevId: head.id, data: remote.data });
    }

    async function chooseFolderByLink(link) {
      if (busy) return;
      busy = true;
      emit('connecting');
      try {
        const raw = String(link || '').trim();
        const inUrl = raw.match(/folders\/([-\w]+)/);
        const bare = !inUrl && /^[-\w]{6,}$/.test(raw) ? [null, raw] : null;
        const m = inUrl || bare;
        if (!m) throw problem('לא זוהה מזהה תיקייה בקישור.');
        const found = await findFolders();
        if (found.length > 1) { ctx.folders = found; emit('folderConflict', '', { folders: found }); return; }
        if (found.length === 1 && found[0].id !== m[1]) throw problem('נמצאה תיקיית סנכרון אחרת ב-Drive. לא בוצע שינוי.');
        await proceedFolder(m[1]);
      } catch (e) { emit('err', displayError(e)); throw e; }
      finally { busy = false; }
    }

    async function createFolderNow() {
      if (busy || state.s !== 'folderDecision') return;
      busy = true;
      linked = null;
      const discovered = ctx.discoveredLegacyIds; ctx = {};
      emit('connecting');
      try {
        if (loadMeta()) throw blockUnknown();
        const existing = await findFolders();
        if (existing.length) { emit('folderConflict', '', { folders: existing }); return; }
        const legacy = await client.listFiles({ name: GN, trashed: false });
        if (!discovered || JSON.stringify(legacy.map(x => x.id).sort()) !== JSON.stringify(discovered) || legacy.length > 1) throw blockUnknown();
        if (hooks.legacyMeta?.()?.id && legacy[0]?.id !== hooks.legacyMeta().id) throw blockUnknown();
        let src;
        if (legacy.length === 1) {
          await checkPrivate(legacy[0].id);
          src = await client.readJson(legacy[0].id);
          clinicData(src.body);
        } else if (!isEmpty(hooks.getLocal())) {
          // No known Drive file: never send pre-existing local data to a possibly different account.
          throw blockUnknown();
        }
        const f = await client.createFolder(FOLDER, { props: { [FOLDER_TAG]: '1' } });
        if (!f.id) throw problem('לא ניתן לאמת יצירת תיקיית הגיבוי.');
        const recheck = await findFolders();
        if (recheck.length !== 1 || recheck[0].id !== f.id) { emit('folderConflict', '', { folders: recheck }); return; }
        if (src) {
          const r = await client.createJson(GN, src.body, { parents: [f.id] });
          if (!r.id || !r.version) throw problem('לא ניתן לאמת העתקת היומן לתיקייה.');
          if (hooks.toast) hooks.toast('היומן הקיים הועתק לתיקיית הסנכרון. הקובץ המקורי נשאר ללא שינוי.');
          return linkExisting(f.id, r.id, { preApproved: true });   // seeds rev-0 from the copied legacy data, never rewrites it
        }
        await proceedFolder(f.id, true);
      } catch (e) { emit('err', displayError(e)); throw e; }
      finally { busy = false; }
    }

    async function pickFolder(id) {
      if (busy) return;
      busy = true;
      emit('connecting');
      try { await proceedFolder(id); }
      catch (e) { emit('err', displayError(e)); throw e; }
      finally { busy = false; }
    }

    async function pickFile(id) {
      if (busy || !ctx.folderId) return;
      busy = true;
      emit('connecting');
      try { await linkExisting(ctx.folderId, id); }
      catch (e) { emit('err', displayError(e)); throw e; }
      finally { busy = false; }
    }

    /* --- write flow: create-only revisions ---
       The canonical file is never updated in place. Every save creates a new immutable
       revision file; the current data is the newest revision. A stale writer therefore
       cannot overwrite anything: both revisions exist, the fork is surfaced, and the
       user resolves it. Safety does not depend on conditional-write (If-Match) support. */

    const revName = (at, w) => 'rev-' + stamp(at) + '-' + w.slice(0, 8) + '.json';
    const byTime = (a, b) => (new Date(a.createdTime) - new Date(b.createdTime)) || (a.id < b.id ? -1 : 1);

    async function listRevs(folderId, fileId) {
      return (await client.listFiles({ parent: folderId, props: { [REV_OF]: fileId }, trashed: false })).sort(byTime);
    }
    const baseOf = r => (r.appProperties && r.appProperties[REV_BASE]) || 'root';

    // Fork resolutions are create-only marker files, so every device sees them.
    async function loadDismissed(folderId, fileId) {
      const markers = await client.listFiles({ parent: folderId, props: { [RES_OF]: fileId }, trashed: false });
      const dismissed = new Set();
      for (const m of markers) {
        try {
          const r = await client.readJson(m.id);
          if (r.body?.format !== 4 || r.body.main !== fileId || !Array.isArray(r.body.dismissed)) throw blockUnknown();
          r.body.dismissed.forEach(id => dismissed.add(id));
        } catch (e) { throw problem('לא ניתן לוודא החלטות התנגשות ב-Drive. הסנכרון נעצר.'); }
      }
      return dismissed;
    }

    // Head by lineage, never by clock: tips are revisions nothing else builds on.
    const tipsOf = (revs, dismissed) => {
      const bases = new Set(revs.filter(r => !dismissed.has(r.id)).map(r => baseOf(r)));
      return revs.filter(r => !dismissed.has(r.id) && !bases.has(r.id));
    };
    function chainDepth(liveById, r) {
      let d = 0, cur = r;
      while (liveById.has(baseOf(cur))) { cur = liveById.get(baseOf(cur)); d++; if (d > 100000) break; }
      return d;
    }
    // { head } | { fork: tips } | { empty: true }
    // A fork is two live revisions SHARING a base. A protected old checkpoint whose child was
    // pruned (dangling lineage) is an archive, not a competing branch: when no base is shared,
    // the head is the tip with the deepest live ancestry; equal depths freeze as ambiguous.
    function resolveHead(revs, dismissed) {
      const live = revs.filter(r => !dismissed.has(r.id));
      if (!live.length) return { empty: true };
      const byBase = new Map();
      for (const r of live) { const b = baseOf(r); byBase.set(b, (byBase.get(b) || []).concat(r)); }
      const groups = [...byBase.values()].filter(g => g.length > 1);
      const tips = tipsOf(live, dismissed);
      if (groups.length) return { fork: tips.length > 1 ? tips : groups[0] };
      if (tips.length === 1) return { head: tips[0] };
      const byId = new Map(live.map(r => [r.id, r]));
      let best = null, bestD = -1, tie = false;
      for (const t of tips) {
        const d = chainDepth(byId, t);
        if (d > bestD) { best = t; bestD = d; tie = false; }
        else if (d === bestD) tie = true;
      }
      if (tie || !best) return { fork: tips };
      return { head: best };
    }

    // Pruning protection: seed/migration-original (base 'root'), every unresolved tip and its
    // base, and anything whose lineage is unclear are never trashed. Keeping more than
    // ROLLING protected revisions is always preferred over trashing a protected one.
    function prunableRevs(revs, dismissed) {
      const res = resolveHead(revs, dismissed);
      const forked = !!res.fork;   // unresolved fork or ambiguous lineage: freeze
      const tips = res.fork || (res.head ? [res.head] : []);
      const protectedIds = new Set();
      for (const r of revs) {
        if (baseOf(r) === 'root') protectedIds.add(r.id);                         // migration original / seed
        if (tips.some(t => t.id === r.id)) protectedIds.add(r.id);                // current head / unresolved fork heads
        if (forked && tips.some(t => baseOf(t) === r.id)) protectedIds.add(r.id); // fork bases
      }
      // Dismissed (resolved-losing) revisions are prunable once resolved. Dangling bases in
      // older history are normal after pruning; lineage checks only need the live tips.
      return { forked, protectedIds, prunable: forked ? [] : revs.filter(r => !protectedIds.has(r.id)).sort(byTime) };
    }

    async function pruneRevs(folderId, fileId) {
      const revs = await listRevs(folderId, fileId);
      const dismissed = await loadDismissed(folderId, fileId);
      const p = prunableRevs(revs, dismissed);
      if (p.forked) return;   // freeze pruning on any unresolved ambiguity
      let excess = revs.length - p.protectedIds.size - ROLLING;   // protected revisions are kept beyond the rolling budget
      if (excess <= 0) return;
      for (const r of p.prunable) {
        if (excess <= 0) break;
        await client.trash(r.id);
        excess--;
      }
      // If protected heads remain, we simply keep more than ROLLING: never trash them.
    }

    async function readRev(revId) {
      const r = await client.readJson(revId);
      const b = r.body;
      if (!record(b) || b.format !== 3) throw problem('קובץ גרסה ב-Drive אינו תקין.');
      return { at: b.at, data: clinicData(b.data) };
    }

    async function createRev(folderId, fileId, base, data, at, w) {
      const staged = { format: 3, main: fileId, base: base, at: at, data: synced(data) };
      const b = await client.createJson(revName(at, w), staged, { parents: [folderId], props: { [REV_OF]: fileId, [REV_BASE]: base } });
      if (!b.id) throw problem('לא ניתן לאמת את שמירת הגיבוי.');
      const verified = await client.readJson(b.id);
      if (JSON.stringify(stable(verified.body)) !== JSON.stringify(stable(staged))) throw problem('לא ניתן לאמת את שמירת הגיבוי.');
      return b.id;
    }


    async function weeklyFolderId(folderId) {
      const list = await client.listFiles({ name: WEEKLY, mimeType: FOLDER_MIME, parent: folderId, props: { [WEEKLY_TAG]: '1' }, trashed: false });
      if (list.length > 1) throw problem('נמצאו כמה תיקיות גיבוי שבועי. העותק השבועי לא בוצע.');
      if (list.length === 1) return list[0].id;
      const j = await client.createFolder(WEEKLY, { parents: [folderId], props: { [WEEKLY_TAG]: '1' } });
      if (!j.id) throw problem('לא ניתן לאמת יצירת תיקיית הגיבוי השבועי.');
      return j.id;
    }

    async function weeklyMaintenance(fileId, folderId, data) {
      if (!record(data) || !Array.isArray(data.clients) || !Array.isArray(data.appts)) throw problem('נתונים לא תקינים. העותק השבועי לא בוצע.');
      const wId = await weeklyFolderId(folderId);
      const wname = 'therapy-practice-weekly-' + weekId(Date.now()) + '.json';
      const dup = await client.listFiles({ name: wname, parent: wId, props: { [WEEK_OF]: fileId }, trashed: false });
      if (dup.length > 1) throw problem('נמצאו כמה עותקים שבועיים לאותו שבוע. לא בוצעה כתיבה.');
      if (!dup.length) {
        const r = await client.createJson(wname, Object.assign({}, synced(data), { ts: Date.now() }), { parents: [wId], props: { [WEEK_OF]: fileId } });
        if (!r.id || !r.version) throw problem('לא ניתן לאמת יצירת העותק השבועי.');
      }
      const list = await client.listFiles({ parent: wId, props: { [WEEK_OF]: fileId }, trashed: false });
      const now = Date.now();
      for (const f of list) {
        const created = f.createdTime ? new Date(f.createdTime).getTime() : NaN;
        if (!Number.isFinite(created)) throw problem('לא ניתן לוודא את גיל העותק השבועי.');
        if (now - created >= WKEEP) await client.trash(f.id);
      }
    }

    async function saveInternal(newData, opts) {
      if (!canSave()) return { blocked: true };
      const target = linked;
      busy = true;
      emit('saving');
      try {
        return await withLock('clinicDrive:' + linked.fileId, async () => {
          await checkPrivate(target.folderId);
          await checkPrivate(target.fileId);
          const revs = await listRevs(linked.folderId, linked.fileId);
          const dismissed = await loadDismissed(linked.folderId, linked.fileId);
          const res = resolveHead(revs, dismissed);
          // Freeze on unresolved ambiguity: no save, no pruning, explicit lineage resolution required.
          if (res.fork) { emit('fork', '', { revisions: res.fork.map(r => ({ id: r.id, createdTime: r.createdTime })) }); return { conflict: true }; }
          const head = res.empty ? null : res.head;
          if (linked !== target || (!head && !opts?.initialize)) throw blockUnknown();
          const currentHeadId = head ? head.id : null;
          // Pre-write check: if the head moved, stop before creating anything.
          if (currentHeadId !== (linked.headRevId || null)) {
            const remote = head ? await readRev(head.id) : null;
            return onConflict(remote ? { headRevId: head.id, data: remote.data } : { data: hooks.getLocal() });
          }
          if (head) {
            const confirmed = await readRev(head.id);
            if (signature(confirmed.data) !== target.tag) return onConflict({headRevId:head.id, data:confirmed.data});
          }
          const w = uid(), at = Date.now();
          const revId = await createRev(linked.folderId, linked.fileId, currentHeadId || 'root', newData, at, w);
          linked = Object.assign({}, linked, { headRevId: revId, tag: signature(newData) });
          persistMeta();
          try { await pruneRevs(linked.folderId, linked.fileId); }
          catch (e) { if (hooks.toast) hooks.toast('מחיקת גיבוי ישן נכשלה: ' + (e.message || '')); }
          try { await weeklyMaintenance(linked.fileId, linked.folderId, newData); }
          catch (e) { if (hooks.toast) hooks.toast('העותק השבועי נכשל: ' + (e.message || '')); }
          emit('ok', new Date().toLocaleTimeString('he-IL'));
          return { version: revId };
        });
      } catch (e) {
        if (e.network) { emit('err', e.message || 'אין חיבור לרשת.', { network: true, retryable: true }); }
        else if (e.status === 403) { emit('err', 'אין הרשאה לגשת לנתונים ב-Drive. לא בוצע שינוי.'); }
        else emit('err', displayError(e));
        throw e;
      } finally { busy = false; }
    }

    const save = data => saveInternal(data);

    /* --- conflict resolution --- */

    async function useRemote() {
      if (busy || state.s !== 'conflict' || !ctx.lastRemote) return;
      hooks.applyRemote(ctx.lastRemote);
      ctx.lastRemote = null;
      if (ctx.seedPending) {
        ctx.seedPending = false;
        return linkExisting(linked.folderId, linked.fileId, { preApproved: true });
      }
      persistMeta();
      emit('ok');
    }

    async function approveLink() {
      if (busy || state.s !== 'linkDecision' || !ctx.pendingLink) return;
      const p = ctx.pendingLink;
      busy = true; ctx.pendingLink = null;
      try { return await linkExisting(p.folderId, p.fileId, { preApproved: true, expectedTag: p.tag }); }
      catch (e) { linked = null; emit('err', displayError(e)); throw e; }
      finally { busy = false; }
    }

    async function useLocal() {
      if (busy || state.s !== 'conflict' || !linked || !ctx.lastRemote) return { blocked: true };
      const initialize = ctx.seedPending === true;
      ctx.lastRemote = null; ctx.seedPending = false;
      state = { s: 'ok', m: '' }; // explicit choice; save still rechecks the exact previously shown head
      return saveInternal(hooks.getLocal(), { initialize });
    }

    async function resolveFork(revId) {
      if (busy || state.s !== 'fork') return { blocked: true };
      if (!linked) throw problem('היומן אינו מחובר ל-Drive.');
      const revs = await listRevs(linked.folderId, linked.fileId);
      const dismissed = await loadDismissed(linked.folderId, linked.fileId);
      const res = resolveHead(revs, dismissed);
      if (!res.fork) throw problem('אין כרגע התנגשות לפתור.');
      if (!res.fork.some(t => t.id === revId)) throw problem('הגרסה שנבחרה אינה חלק מההתנגשות.');
      const chosen = await readRev(revId);
      const losers = res.fork.filter(t => t.id !== revId).map(t => t.id);
      // The resolution is itself a create-only marker, so every device sees it.
      const at = Date.now(), w = uid();
      const marker = await client.createJson('resolution-' + stamp(at) + '-' + w.slice(0, 8) + '.json',
        { format: 4, main: linked.fileId, chosen: revId, dismissed: losers, at: at },
        { parents: [linked.folderId], props: { [RES_OF]: linked.fileId } });
      if (!marker.id) throw problem('לא ניתן לאמת את רישום ההכרעה.');
      // Linearize: a new revision on top of the chosen branch. The other branch stays as a backup.
      linked = Object.assign({}, linked, { headRevId: revId, tag: signature(chosen.data) });
      persistMeta();
      state = { s: 'ok', m: '' };
      const result = await saveInternal(chosen.data);
      if (!result || result.conflict) return result;
      hooks.applyRemote(chosen.data);
      return result;
    }

    /* --- restore from a rolling backup --- */

    async function listBackups() {
      if (!linked) return [];
      return (await listRevs(linked.folderId, linked.fileId)).slice(0, -1).reverse();
    }

    async function readBackup(revId) { return readRev(revId); }

    async function restoreBackup(revId) {
      if (!canSave()) return { blocked: true };
      if (!linked) throw problem('היומן אינו מחובר ל-Drive.');
      const chosen = await readRev(revId);
      const result = await save(chosen.data);   // create-only: every earlier revision stays available
      if (!result || result.conflict) return result;
      hooks.applyRemote(chosen.data);
      return result;
    }

    function disconnect() { linked = null; ctx = {}; emit('off'); }

    async function pull() { return start(); }

    return {
      subscribe, getState, getLinked, canSave,
      start, chooseFolderByLink, createFolderNow, pickFolder, pickFile,
      save, useRemote, useLocal, resolveFork, pull, approveLink,
      listBackups, readBackup, restoreBackup,
      disconnect,
      isPending: data => !!linked && signature(data) !== linked.tag,
      constants: { FOLDER, WEEKLY, GN, ROLLING, WKEEP }
    };
  }

  /* --- browser Google Drive client (drive.file scope) --- */

  function googleDriveClient(getToken, invalidateToken = () => {}) {
    const GU = 'https://www.googleapis.com/';
    const esc = s => String(s).replace(/'/g, "\\'");
    async function call(url, o) {
      o = o || {};
      const token = await getToken();
      let r;
      try {
        r = await fetch(url, Object.assign({}, o, { headers: Object.assign({ Authorization: 'Bearer ' + token }, o.headers || {}) }));
      } catch (e) { throw problem('אין חיבור לרשת. הבדיקה תחודש כשהחיבור יחזור.', { network: true }); }
      if (r.status === 401) { invalidateToken(token); throw problem('פג תוקף החיבור ל-Google Drive. יש להתחבר מחדש. לא בוצעה כתיבה.', { status: 401 }); }
      if (!r.ok) throw problem('לא ניתן לגשת לנתונים ב-Google Drive (' + r.status + ').', { status: r.status });
      return r;
    }
    function qString(q) {
      const parts = ['trashed=' + (q.trashed ? 'true' : 'false')];
      if (q.name) parts.push("name='" + esc(q.name) + "'");
      if (q.mimeType) parts.push("mimeType='" + q.mimeType + "'");
      if (q.parent) parts.push("'" + q.parent + "' in parents");
      if (q.props) for (const k of Object.keys(q.props)) parts.push("appProperties has { key='" + k + "' and value='" + esc(q.props[k]) + "' }");
      return parts.join(' and ');
    }
    const FIELDS = 'id,name,version,createdTime,trashed,mimeType,appProperties,parents';
    return {
      async listFiles(q) {
        let list = [], pageToken;
        do {
          const url = new URL(GU + 'drive/v3/files');
          url.search = new URLSearchParams(Object.assign({ q: qString(q), pageSize: '100', fields: 'nextPageToken,incompleteSearch,files(' + FIELDS + ')' }, pageToken ? { pageToken: pageToken } : {})).toString();
          const r = await (await call(url)).json();
          if (r.incompleteSearch || !Array.isArray(r.files)) throw problem('לא ניתן להשלים בדיקה ב-Drive.');
          list = list.concat(r.files);
          pageToken = r.nextPageToken;
        } while (pageToken);
        return list;
      },
      async getMeta(id) {
        const r = await (await call(GU + 'drive/v3/files/' + encodeURIComponent(id) + '?fields=' + FIELDS)).json();
        return r;
      },
      async readJson(id) {
        const r = await call(GU + 'drive/v3/files/' + encodeURIComponent(id) + '?alt=media');
        return { body: await r.json(), etag: r.headers.get('ETag') };
      },
      async updateJson(id, data, etag) {
        const r = await call(GU + 'upload/drive/v3/files/' + encodeURIComponent(id) + '?uploadType=media&fields=id,version', {
          method: 'PATCH',
          headers: Object.assign({ 'Content-Type': 'application/json' }, etag ? { 'If-Match': etag } : {}),
          body: JSON.stringify(data)
        });
        return r.json();
      },
      async createJson(name, data, o) {
        o = o || {};
        const boundary = 'tp_' + uid();
        const meta = JSON.stringify(Object.assign({ name: name, mimeType: 'application/json' }, o.parents ? { parents: o.parents } : {}, o.props ? { appProperties: o.props } : {}));
        const body = '--' + boundary + '\r\nContent-Type: application/json\r\n\r\n' + meta + '\r\n--' + boundary + '\r\nContent-Type: application/json\r\n\r\n' + JSON.stringify(data) + '\r\n--' + boundary + '--';
        const r = await call(GU + 'upload/drive/v3/files?uploadType=multipart&ignoreDefaultVisibility=true&fields=id,version', {
          method: 'POST', headers: { 'Content-Type': 'multipart/related; boundary=' + boundary }, body: body
        });
        return r.json();
      },
      async createFolder(name, o) {
        o = o || {};
        const r = await call(GU + 'drive/v3/files?fields=id', {
          method: 'POST', headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify(Object.assign({ name: name, mimeType: FOLDER_MIME }, o.parents ? { parents: o.parents } : {}, o.props ? { appProperties: o.props } : {}))
        });
        return r.json();
      },
      async trash(id) {
        const r = await call(GU + 'drive/v3/files/' + encodeURIComponent(id) + '?fields=id,trashed', {
          method: 'PATCH', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ trashed: true })
        });
        const j = await r.json();
        if (j.trashed !== true) throw problem('לא ניתן לאמת העברה של קובץ לסל.');
      },
      async permissions(id) {
        const r = await (await call(GU + 'drive/v3/files/' + encodeURIComponent(id) + '/permissions?fields=permissions(type,role,deleted)')).json();
        return r.permissions || [];
      }
    };
  }

  function assertClinicData(d) {
    if (!record(d) || !Array.isArray(d.clients) || !d.clients.every(c => record(c) && typeof c.id === 'string')
      || !Array.isArray(d.appts) || !d.appts.every(a => record(a) && typeof a.id === 'string' && typeof a.date === 'string' && typeof a.start === 'string')
      || !record(d.sums) || !Object.values(d.sums).every(record) || !record(d.notif))
      throw problem('קובץ היומן ב-Drive אינו תקין. לא בוצעה כתיבה.');
    return synced(d);
  }

  return { createEngine, googleDriveClient, SyncError, stable, signature, synced, isEmpty, assertClinicData, constants: { FOLDER, WEEKLY, GN, FOLDER_TAG, WEEKLY_TAG, BACKUP_OF, WEEK_OF, ROLLING, WKEEP } };
});
