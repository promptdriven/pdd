// Prompt: prompts/cli/client-jit-host.prompt.md

import { chmodSync, closeSync, lstatSync, mkdirSync, openSync } from 'node:fs';
import { homedir } from 'node:os';
import { join } from 'node:path';
import { parseJson, stringifyJson } from './module-host.mjs';

export const CACHE_SCHEMA_VERSION = 1;

// node:sqlite prints an experimental warning on load. Keep stderr clean for the bridge's callers.
const { DatabaseSync } = await (async () => {
  const emitWarning = process.emitWarning;
  process.emitWarning = (warning, ...rest) =>
    /SQLite/.test(String(warning?.message ?? warning)) ? undefined : emitWarning.call(process, warning, ...rest);
  try { return await import('node:sqlite'); }
  finally { process.emitWarning = emitWarning; }
})();

export function defaultStateDir(env = process.env) {
  return env.PDD_STATE_DIR || join(env.HOME || homedir(), '.local', 'state', 'pdd');
}

function validWorkspace(workspace) {
  if (typeof workspace !== 'string' || !workspace || workspace.length > 256 || /[\x00-\x1f\x7f]/.test(workspace)) {
    throw new TypeError('Invalid Client JIT workspace');
  }
  return workspace;
}

function privateFile(path) {
  let existing = null;
  try { existing = lstatSync(path); } catch (error) { if (error.code !== 'ENOENT') throw error; }
  if (existing && !existing.isFile()) throw new Error('The Client JIT inventory path is not a regular file');
  if (!existing) closeSync(openSync(path, 'a', 0o600));
  chmodSync(path, 0o600);
}

function summarize(state) {
  const records = Object.values(state.records ?? {});
  const ready = records.filter(entry => entry?.record);
  return {
    artifacts: ready.length,
    rejected: records.filter(entry => !entry?.record).length,
    pins: Object.keys(state.pins ?? {}).length,
    demand: Object.keys(state.demand ?? {}).length,
    revoked: Object.keys(state.revocations ?? {}).length,
    artifact_bytes: Object.values(state.blobs ?? {}).reduce((sum, blob) =>
      sum + (typeof blob === 'string' ? Math.floor(blob.length * 3 / 4) : 0), 0),
    compiling: state.lease?.expires > Date.now() ? state.lease.state ?? 'candidate' : null,
    targets: ready.map(({ record }) => ({
      path: record.target?.path, operation: record.target?.operation, semantic_digest: record.target?.semantic_digest,
      artifact_digest: record.artifact_digest, profile: record.profile, compiler_id: record.compiler_id,
      validated_at: record.validated_at,
    })).sort((a, b) => (a.path + '#' + a.operation).localeCompare(b.path + '#' + b.operation)),
  };
}

function removeRecords(state, matches) {
  const removed = [];
  for (const [key, entry] of Object.entries(state.records ?? {})) {
    const target = entry?.record?.target;
    if (target && matches(target)) {
      removed.push({ path: target.path, operation: target.operation, semantic_digest: target.semantic_digest });
      delete state.records[key];
    }
  }
  for (const [key, pin] of Object.entries(state.pins ?? {})) {
    if (pin?.record?.target && matches(pin.record.target)) delete state.pins[key];
  }
  const referenced = new Set([...Object.values(state.records ?? {}), ...Object.values(state.pins ?? {})]
    .map(entry => entry?.record?.artifact_digest));
  for (const digest of Object.keys(state.blobs ?? {})) {
    if (!referenced.has(digest)) delete state.blobs[digest];
  }
  return removed;
}

export function openArtifactCache({ stateDir = defaultStateDir(), filename } = {}) {
  const dir = join(stateDir, 'client-jit');
  mkdirSync(dir, { recursive: true, mode: 0o700 });
  chmodSync(dir, 0o700);
  const path = filename ?? join(dir, 'inventory.sqlite');
  privateFile(path);
  const db = new DatabaseSync(path);
  db.exec(`PRAGMA busy_timeout=5000;
    CREATE TABLE IF NOT EXISTS inventory (workspace TEXT PRIMARY KEY, data TEXT NOT NULL, updated_at INTEGER NOT NULL);
    CREATE TABLE IF NOT EXISTS scratch (workspace TEXT NOT NULL, key TEXT NOT NULL, data TEXT NOT NULL,
      updated_at INTEGER NOT NULL, PRIMARY KEY (workspace, key));
    CREATE TABLE IF NOT EXISTS counters (workspace TEXT NOT NULL, name TEXT NOT NULL, value INTEGER NOT NULL,
      PRIMARY KEY (workspace, name));
    PRAGMA user_version=${CACHE_SCHEMA_VERSION};`);
  const sql = {
    read: db.prepare('SELECT data FROM inventory WHERE workspace = ?'),
    write: db.prepare('INSERT OR REPLACE INTO inventory (workspace, data, updated_at) VALUES (?, ?, ?)'),
    drop: db.prepare('DELETE FROM inventory WHERE workspace = ?'),
    list: db.prepare('SELECT workspace, data, updated_at FROM inventory ORDER BY workspace'),
    scratchRead: db.prepare('SELECT data FROM scratch WHERE workspace = ? AND key = ?'),
    scratchWrite: db.prepare('INSERT OR REPLACE INTO scratch (workspace, key, data, updated_at) VALUES (?, ?, ?, ?)'),
    scratchDrop: db.prepare('DELETE FROM scratch WHERE workspace = ?'),
    count: db.prepare(`INSERT INTO counters (workspace, name, value) VALUES (?, ?, ?)
      ON CONFLICT (workspace, name) DO UPDATE SET value = value + excluded.value`),
    counters: db.prepare('SELECT name, value FROM counters WHERE workspace = ?'),
  };
  let open = true;

  // One synchronous read-modify-write under SQLite's write lock. A failed update leaves the row unchanged.
  function atomic(read, write, update) {
    if (!open) throw new Error('The Client JIT inventory is closed');
    db.exec('BEGIN IMMEDIATE');
    try {
      const row = read();
      const state = row ? parseJson(row.data) : {};
      const result = update(state);
      if (result && typeof result.then === 'function') throw new TypeError('Client JIT cache updates must be synchronous');
      write(stringifyJson(state));
      db.exec('COMMIT');
      return result;
    } catch (error) {
      db.exec('ROLLBACK');
      throw error;
    }
  }

  const cache = {
    path,
    transact(workspace, update) {
      validWorkspace(workspace);
      return atomic(() => sql.read.get(workspace), data => sql.write.run(workspace, data, Date.now()), update);
    },
    // Journal and world rows for one workspace, kept apart from the inventory row.
    scratch(workspace) {
      validWorkspace(workspace);
      return {
        transact: (key, update) => atomic(() => sql.scratchRead.get(workspace, String(key)),
          data => sql.scratchWrite.run(workspace, String(key), data, Date.now()), update),
      };
    },
    count(workspace, name, delta = 1) {
      validWorkspace(workspace);
      if (!Number.isSafeInteger(delta)) throw new TypeError('Invalid counter delta');
      sql.count.run(workspace, String(name), delta);
    },
    counters(workspace) {
      validWorkspace(workspace);
      return Object.fromEntries(sql.counters.all(workspace).map(row => [row.name, Number(row.value)]));
    },
    status(workspace) {
      const rows = sql.list.all().filter(row => workspace === undefined || row.workspace === workspace);
      const workspaces = rows.map(row => ({
        workspace: row.workspace, updated_at: new Date(Number(row.updated_at)).toISOString(),
        ...summarize(parseJson(row.data)), counters: cache.counters(row.workspace),
      }));
      if (workspace !== undefined && !workspaces.length) {
        workspaces.push({ workspace, updated_at: null, ...summarize({}), counters: cache.counters(workspace) });
      }
      return { path, schema_version: CACHE_SCHEMA_VERSION, workspaces };
    },
    // Remove every artifact of a workspace, or only those for one prompt operation.
    invalidate(workspace, { path: promptPath, operation } = {}) {
      validWorkspace(workspace);
      if (promptPath === undefined && operation === undefined) {
        const before = cache.status(workspace).workspaces[0];
        db.exec('BEGIN IMMEDIATE');
        try {
          sql.drop.run(workspace);
          sql.scratchDrop.run(workspace);
          db.exec('COMMIT');
        } catch (error) {
          db.exec('ROLLBACK');
          throw error;
        }
        if (before.targets.length) cache.count(workspace, 'invalidated', before.targets.length);
        return { removed: before.targets };
      }
      const removed = cache.transact(workspace, state => removeRecords(state, target =>
        target.path === promptPath && (operation === undefined || target.operation === operation)));
      if (removed.length) cache.count(workspace, 'invalidated', removed.length);
      return { removed };
    },
    // The newest stored artifact bytes for one exact target (path, operation, semantic digest), or null.
    artifactFor(workspace, target) {
      return cache.transact(workspace, state => {
        const entries = [...Object.values(state.records ?? {}), ...Object.values(state.pins ?? {})]
          .filter(entry => entry?.record?.target?.path === target.path &&
            entry.record.target.operation === target.operation &&
            entry.record.target.semantic_digest === target.semantic_digest &&
            typeof state.blobs?.[entry.record.artifact_digest] === 'string')
          .sort((a, b) => String(b.record.validated_at).localeCompare(String(a.record.validated_at)));
        return entries.length ? Buffer.from(state.blobs[entries[0].record.artifact_digest], 'base64') : null;
      });
    },
    // Drop artifacts whose prompt operation still exists but whose semantic digest changed.
    invalidateStale(workspace, currentTargets) {
      const current = new Map(currentTargets.map(target => [target.path + '#' + target.operation, target.semantic_digest]));
      const removed = cache.transact(workspace, state => removeRecords(state, target =>
        current.has(target.path + '#' + target.operation) &&
        current.get(target.path + '#' + target.operation) !== target.semantic_digest));
      if (removed.length) cache.count(workspace, 'invalidated', removed.length);
      return { removed };
    },
    close() {
      if (!open) return;
      open = false;
      db.close();
    },
  };
  return cache;
}
