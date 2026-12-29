// A small stand-in for the pdd.door.v2 Host in crates/pdd-runtime: one program per case, one setup frame, then the
// calls. It answers local SQL from an in-memory database, as the real Host does for `sql.local_query`.
import { spawn } from 'node:child_process';
import { createInterface } from 'node:readline';
import { DatabaseSync } from 'node:sqlite';
import { fileURLToPath } from 'node:url';

const ADAPTER = process.env.PDD_TEST_DOOR_JS ?? fileURLToPath(new URL('../../runtime-jit/door-v2-js.mjs', import.meta.url));

/**
 * Runs `calls`, each `[prompt, op, input]`, in one program. `databases` is `{ name: { seed, grants } }`, and
 * `prompts` answers nested calls by `path#op`. Gives one `{ result }` or `{ error }` per call, or `{ stopped }`
 * when the program ended.
 */
export async function runDoor(root, { setup, databases = {} }, calls, prompts = {}) {
  const open = Object.fromEntries(Object.entries(databases).map(([name, { seed, grants }]) => {
    const db = new DatabaseSync(':memory:');
    db.exec(seed);
    if (!grants.write) db.exec('PRAGMA query_only = ON');
    return [name, db];
  }));
  const child = spawn(process.execPath, [ADAPTER, '--root', root, setup.file], { cwd: root, env: {}, stdio: ['pipe', 'pipe', 'pipe'] });
  let stderr = '';
  child.stderr.on('data', data => { stderr += data; });
  child.stdin.on('error', () => {});
  const lines = createInterface({ input: child.stdout })[Symbol.asyncIterator]();
  let timer;
  const late = new Promise(resolve => { timer = setTimeout(() => resolve({ stopped: 'timeout' }), 15_000); });
  const read = () => Promise.race([late, lines.next().then(line => (line.done ? { stopped: stderr.trim() || 'exit' } : JSON.parse(line.value)))]);
  const send = frame => child.stdin.write(JSON.stringify(frame) + '\n');
  const sql = ({ resource, sql: text, params }) => {
    const statement = open[resource].prepare(text);
    const list = Array.isArray(params) ? params : [params];
    const columns = statement.columns().map(column => column.name);
    if (!columns.length) return { columns, rows: [], rowCount: 0, affectedRows: Number(statement.run(...list).changes), lastInsertId: null };
    statement.setReturnArrays?.(true);
    const rows = statement.all(...list).map(row => (Array.isArray(row) ? row : columns.map(column => row[column])));
    return { columns, rows, rowCount: rows.length, affectedRows: null, lastInsertId: null };
  };
  const answer = frame => {
    if (frame.invoke) {
      const { prompt, op, input } = frame.invoke;
      return { invoke_result: prompts[`${prompt}#${op}`](input) };
    }
    try { return { reply: sql(frame.port.args) }; } catch { return { error: { code: 'door-db-operation-failed', declared: false } }; }
  };
  const outcomes = [];
  try {
    send({ v: 'pdd.door.v2', setup });
    const ready = await read();
    if (!ready.setup_ok) return calls.map(() => ready);
    for (const [index, [prompt, op, input]] of calls.entries()) {
      send({ v: 'pdd.door.v2', id: index + 1, call: { prompt, op, input } });
      let frame = await read();
      while (frame.port || frame.invoke) {
        send({ id: frame.id, ...answer(frame) });
        frame = await read();
      }
      if (frame.stopped) return [...outcomes, ...calls.slice(index).map(() => frame)];
      outcomes.push('result' in frame ? { result: frame.result } : { error: frame.error });
    }
    return outcomes;
  } finally {
    clearTimeout(timer);
    child.kill('SIGKILL');
    for (const db of Object.values(open)) db.close();
  }
}
