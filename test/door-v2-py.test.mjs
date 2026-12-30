import test from 'node:test';
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtempSync, mkdirSync, readFileSync, writeFileSync, symlinkSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const runner = resolve(fileURLToPath(new URL('../runtime-jit/door-v2-py.py', import.meta.url)));

function sha256(buf) {
  return createHash('sha256').update(buf).digest('hex');
}

const PYTHON_BIN = spawnSync('python3', ['--version'], { encoding: 'utf8' }).status === 0 ? 'python3' : 'python';

function runPyDoor(cwd, args, frames, extraEnv, pythonBin = PYTHON_BIN) {
  const input = frames.map(f => (typeof f === 'string' ? f : JSON.stringify(f))).join('\n') + '\n';
  return spawnSync(pythonBin, [runner, ...args], {
    ...(extraEnv ? { env: { ...process.env, ...extraEnv } } : {}),
    cwd,
    input,
    encoding: 'utf8',
    timeout: 15000,
  });
}

function parseLines(stdout) {
  return stdout
    .trim()
    .split('\n')
    .filter(Boolean)
    .map(l => JSON.parse(l));
}

test('door-v2-py: single-module setup, named params with omitted unset, stdout redirect, and fixed clock', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-py-door-'));
  try {
    const appSrc = [
      'import datetime, time',
      'def greet(name, greeting="Hello", suffix="!"):',
      '    print("diagnostic output must go to stderr")',
      '    return {',
      '        "msg": f"{greeting}, {name}{suffix}",',
      '        "iso": datetime.datetime.now(datetime.timezone.utc).isoformat().replace("+00:00", "Z"),',
      '        "utcnow": datetime.datetime.utcnow().isoformat() + "Z",',
      '        "today": datetime.date.today().isoformat(),',
      '        "epoch": int(time.time()),',
      '        "epoch_ns": time.time_ns(),',
      '    }',
      '',
    ].join('\n');
    writeFileSync(join(dir, 'app.py'), appSrc);
    const hash = sha256(appSrc);

    const res = runPyDoor(dir, ['--root', dir, 'app.py'], [
      {
        v: 'pdd.door.v2',
        setup: {
          file: 'app.py',
          params: ['name', 'greeting', 'suffix'],
          file_hashes: { 'app.py': hash },
          fixed_time: '2026-01-15T12:00:00Z',
        },
      },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'app.prompt.md', op: 'greet', input: { name: 'Ada' } } },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'app.prompt.md', op: 'greet', input: { name: 'Ada', greeting: 'Hi' } } },
    ]);
    assert.equal(res.status, 0, res.stderr);
    assert.match(res.stderr, /diagnostic output must go to stderr/);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], {
      id: 1,
      result: {
        msg: 'Hello, Ada!',
        iso: '2026-01-15T12:00:00Z',
        utcnow: '2026-01-15T12:00:00Z',
        today: '2026-01-15',
        epoch: 1768478400,
        epoch_ns: 1768478400000000000,
      },
    });
    assert.equal(out[2].id, 2);
    assert.equal(out[2].result.msg, 'Hi, Ada!');
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: hash mismatch, empty file_hashes, and symlink escape fail closed', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-py-hash-'));
  const outside = mkdtempSync(join(tmpdir(), 'pdd-py-out-'));
  try {
    writeFileSync(join(dir, 'app.py'), 'def ok(): return 1\n');
    writeFileSync(join(outside, 'secret.py'), 'def leak(): return "secret"\n');
    let canSymlink = true;
    try {
      symlinkSync(join(outside, 'secret.py'), join(dir, 'escape.py'));
    } catch (err) {
      if (err && (err.code === 'EPERM' || err.code === 'EACCES')) canSymlink = false;
      else throw err;
    }

    // Wrong hash
    const bad = runPyDoor(dir, ['--root', dir, 'app.py'], [
      { v: 'pdd.door.v2', setup: { file: 'app.py', file_hashes: { 'app.py': '0'.repeat(64) } } },
    ]);
    assert.equal(bad.status, 0);
    assert.deepEqual(parseLines(bad.stdout), [{ v: 'pdd.door.v2', error: { code: 'door-hash-mismatch' } }]);

    // Empty file_hashes {}
    const empty = runPyDoor(dir, ['--root', dir, 'app.py'], [
      { v: 'pdd.door.v2', setup: { file: 'app.py', file_hashes: {} } },
    ]);
    assert.equal(empty.status, 0);
    assert.deepEqual(parseLines(empty.stdout), [{ v: 'pdd.door.v2', error: { code: 'door-hash-mismatch' } }]);

    // Symlink escaping root
    if (canSymlink) {
      const esc = runPyDoor(dir, ['--root', dir, '.'], [
        { v: 'pdd.door.v2', setup: { file: 'escape.py' } },
      ]);
      assert.equal(esc.status, 0);
      assert.deepEqual(parseLines(esc.stdout), [{ v: 'pdd.door.v2', error: { code: 'door-hash-mismatch' } }]);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
    rmSync(outside, { recursive: true, force: true });
  }
});

test('door-v2-py: positive error disclosure sanitizes system/undeclared errors and preserves declared errors', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-py-err-'));
  try {
    writeFileSync(
      join(dir, 'errs.py'),
      [
        'class DomainErr(Exception):',
        '    def __init__(self, code, msg, declared=True, details=None):',
        '        super().__init__(msg)',
        '        self.code = code',
        '        self.declared = declared',
        '        self.details = details',
        'def os_err():',
        '    e = OSError("permission denied /etc/shadow")',
        '    e.code = "QUOTA_EXCEEDED"',
        '    e.errno = 13',
        '    raise e',
        'def type_err():',
        '    e = TypeError("internal type crash")',
        '    e.code = "QUOTA_EXCEEDED"',
        '    raise e',
        'def undeclared_err():',
        '    raise DomainErr("SECRET_INTERNAL", "db password", declared=False)',
        'def undeclared_code():',
        '    raise DomainErr("UNLISTED_CODE", "nope", declared=False)',
        'def declared_utf8():',
        '    raise DomainErr("QUOTA_EXCEEDED", "é" * 800, declared=True, details={"limit": 5})',
        '',
      ].join('\n'),
    );
    const res = runPyDoor(dir, ['--root', dir, 'errs.py'], [
      { v: 'pdd.door.v2', setup: { file: 'errs.py', declared_errors: ['QUOTA_EXCEEDED'] } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'errs.prompt.md', op: 'os_err', input: {} } },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'errs.prompt.md', op: 'type_err', input: {} } },
      { v: 'pdd.door.v2', id: 3, call: { prompt: 'errs.prompt.md', op: 'undeclared_err', input: {} } },
      { v: 'pdd.door.v2', id: 4, call: { prompt: 'errs.prompt.md', op: 'undeclared_code', input: {} } },
      { v: 'pdd.door.v2', id: 5, call: { prompt: 'errs.prompt.md', op: 'declared_utf8', input: {} } },
    ]);
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], { id: 1, error: { code: 'door-application-error' } });
    assert.deepEqual(out[2], { id: 2, error: { code: 'door-application-error' } });
    assert.deepEqual(out[3], { id: 3, error: { code: 'door-application-error' } });
    assert.deepEqual(out[4], { id: 4, error: { code: 'door-application-error' } });
    assert.equal(out[5].id, 5);
    assert.equal(out[5].error.code, 'QUOTA_EXCEEDED');
    assert.ok(Buffer.byteLength(out[5].error.message, 'utf8') <= 1024);
    assert.deepEqual(out[5].error.details, { limit: 5 });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: envelope validation rejects duplicate keys and non-canonical id while allowing nested 1e2', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-py-env-'));
  try {
    writeFileSync(join(dir, 'echo.py'), 'def echo(nested): return {"nested": nested}\n');

    // Nested scientific notation `1e2` is allowed
    const ok = runPyDoor(dir, ['--root', dir, 'echo.py'], [
      '{"v":"pdd.door.v2","setup":{"file":"echo.py","params":["nested"]}}',
      '{"v":"pdd.door.v2","id":1,"call":{"prompt":"echo.prompt.md","op":"echo","input":{"nested":{"id":1e2}}}}',
    ]);
    assert.equal(ok.status, 0, ok.stderr);
    assert.deepEqual(parseLines(ok.stdout), [
      { v: 'pdd.door.v2', setup_ok: true },
      { id: 1, result: { nested: { id: 100 } } },
    ]);

    // Envelope `id: 1e2` rejected
    const badId = runPyDoor(dir, ['--root', dir, 'echo.py'], [
      '{"v":"pdd.door.v2","setup":{"file":"echo.py"}}',
      '{"v":"pdd.door.v2","id":1e2,"call":{"prompt":"echo.prompt.md","op":"echo","input":{}}}',
    ]);
    assert.equal(badId.status, 1);
    assert.match(badId.stderr, /door-invalid-frame/);

    // Duplicate top-level key rejected
    const dup = runPyDoor(dir, ['--root', dir, 'echo.py'], [
      '{"v":"pdd.door.v2","v":"pdd.door.v2","setup":{"file":"echo.py"}}',
    ]);
    assert.equal(dup.status, 1);
    assert.match(dup.stderr, /door-invalid-frame/);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: swapped module re-exports self-defined error class for callers', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-py-self-err-'));
  try {
    mkdirSync(join(dir, 'pkg'));
    writeFileSync(join(dir, 'pkg/__init__.py'), '');
    writeFileSync(
      join(dir, 'pkg/stock.py'),
      'class MissingItem(Exception):\n    pass\ndef take(sku):\n    raise MissingItem(sku)\n',
    );
    writeFileSync(
      join(dir, 'pkg/caller.py'),
      [
        'from pkg.stock import MissingItem, take',
        'def run(sku):',
        '    try:',
        '        take(sku)',
        '        return "ok"',
        '    except MissingItem:',
        '        return "caught"',
        '',
      ].join('\n'),
    );
    const res = runPyDoor(dir, ['--root', dir, '.'], [
      {
        v: 'pdd.door.v2',
        setup: {
          modules: {
            'prompts/caller.prompt.md': { file: 'pkg/caller.py', operations: { run: ['sku'] } },
            'prompts/stock.prompt.md': {
              file: 'pkg/stock.py',
              operations: { take: ['sku'] },
              swap: { kind: 'prompt', prompt: 'prompts/stock.prompt.md' },
              errors: { MISSING_ITEM: 'pkg/stock.py#MissingItem' },
            },
          },
        },
      },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/caller.prompt.md', op: 'run', input: { sku: 'x' } } },
      { id: 1, error: { code: 'MISSING_ITEM', declared: true } },
    ]);
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], {
      id: 1,
      invoke: { prompt: 'prompts/stock.prompt.md', op: 'take', input: { sku: 'x' } },
    });
    assert.deepEqual(out[2], { id: 1, result: 'caught' });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: fixed clock preserves isinstance(dt, date/datetime) and DST fold', t => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-py-clock-meta-'));
  try {
    writeFileSync(
      join(dir, 'clk.py'),
      [
        'import datetime',
        'from zoneinfo import ZoneInfo, ZoneInfoNotFoundError',
        'try:',
        '    _NY = ZoneInfo("America/New_York")',
        'except ZoneInfoNotFoundError:',
        '    _NY = None',
        'def check():',
        '    now = datetime.datetime.now(datetime.timezone.utc)',
        '    today = datetime.date.today()',
        '    out = {',
        '        "dt_is_dt": isinstance(now, datetime.datetime),',
        '        "dt_is_date": isinstance(now, datetime.date),',
        '        "dt_date_is_date": isinstance(now.date(), datetime.date),',
        '        "today_is_date": isinstance(today, datetime.date),',
        '        "has_tzdata": _NY is not None,',
        '    }',
        '    if _NY is not None:',
        '        ny = datetime.datetime.now(_NY)',
        '        out["ny_fold"] = ny.fold',
        '        out["ny_ts"] = int(ny.timestamp())',
        '    return out',
        '',
      ].join('\n'),
    );
    // 2026-11-01T05:30:00Z is 01:30 EDT (fold=0); 06:30:00Z is 01:30 EST (fold=1) in America/New_York!
    const res = runPyDoor(dir, ['--root', dir, 'clk.py'], [
      { v: 'pdd.door.v2', setup: { file: 'clk.py', fixed_time: '2026-11-01T06:30:00Z' } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'clk.prompt.md', op: 'check', input: {} } },
    ]);
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    const r = out[1].result;
    assert.equal(r.dt_is_dt, true);
    assert.equal(r.dt_is_date, true);
    assert.equal(r.dt_date_is_date, true);
    assert.equal(r.today_is_date, true);
    if (!r.has_tzdata) {
      t.skip('system tzdata unavailable for America/New_York');
      return;
    }
    assert.equal(r.ny_fold, 1);
    assert.equal(r.ny_ts, 1793514600);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: blocks unpinned sourceless .pyc, stdlib collision json.py, undeclared op, and cross-prompt swap errors', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-py-hard-'));
  try {
    // 1. Sourceless .pyc in workspace root must be rejected with door-hash-mismatch when pinned
    writeFileSync(join(dir, 'main_mod.py'), 'def load_pyc():\n    import sneaky\n    return sneaky.x\n');
    writeFileSync(join(dir, 'sneaky.pyc'), 'not-even-executed');
    const mainHash = sha256(readFileSync(join(dir, 'main_mod.py')));
    const pycRes = runPyDoor(dir, ['--root', dir, 'main_mod.py'], [
      { v: 'pdd.door.v2', setup: { file: 'main_mod.py', file_hashes: { 'main_mod.py': mainHash } } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'main.prompt.md', op: 'load_pyc', input: {} } },
    ]);
    assert.equal(pycRes.status, 0, pycRes.stderr);
    assert.deepEqual(parseLines(pycRes.stdout)[1], {
      id: 1,
      error: { code: 'door-hash-mismatch', declared: false },
    });

    // 2. Project file named `json.py` dispatches user code instead of stdlib `json`
    writeFileSync(join(dir, 'json.py'), 'def parse_it(x): return {"from_user_json": x}\n');
    const jsonRes = runPyDoor(dir, ['--root', dir, 'json.py'], [
      { v: 'pdd.door.v2', setup: { file: 'json.py', params: ['x'] } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'json.prompt.md', op: 'parse_it', input: { x: 7 } } },
    ]);
    assert.equal(jsonRes.status, 0, jsonRes.stderr);
    assert.deepEqual(parseLines(jsonRes.stdout)[1], { id: 1, result: { from_user_json: 7 } });

    // 3. Swapped module with relative import + different swap.prompt + declared KeyError subclass + op allowlist
    mkdirSync(join(dir, 'pkg'));
    writeFileSync(join(dir, 'pkg/__init__.py'), '');
    writeFileSync(join(dir, 'pkg/models.py'), 'TAG = "rel-ok"\n');
    writeFileSync(
      join(dir, 'pkg/stock.py'),
      'from .models import TAG\nclass MissingSku(KeyError):\n    tag = TAG\ndef take(sku):\n    raise MissingSku(sku)\n',
    );
    writeFileSync(
      join(dir, 'pkg/caller.py'),
      [
        'from pkg.stock import MissingSku, take',
        'def helper(): return "should-not-dispatch"',
        'def run(sku):',
        '    try:',
        '        take(sku)',
        '        return "ok"',
        '    except MissingSku as e:',
        '        return f"caught:{e.tag}"',
        'def rethrow(sku):',
        '    raise MissingSku(sku)',
        '',
      ].join('\n'),
    );
    const crossRes = runPyDoor(dir, ['--root', dir, '.'], [
      {
        v: 'pdd.door.v2',
        setup: {
          modules: {
            'prompts/caller.prompt.md': {
              file: 'pkg/caller.py',
              operations: { run: ['sku'], rethrow: ['sku'] },
              errors: { MISSING_SKU: 'pkg/stock.py#MissingSku' },
            },
            'prompts/stock_alias.prompt.md': {
              file: 'pkg/stock.py',
              operations: { take: ['sku'] },
              swap: { kind: 'prompt', prompt: 'prompts/other_stock.prompt.md' },
              errors: { MISSING_SKU: 'pkg/stock.py#MissingSku' },
            },
          },
        },
      },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/caller.prompt.md', op: 'run', input: { sku: 'a' } } },
      { id: 1, error: { code: 'MISSING_SKU', declared: true } },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/caller.prompt.md', op: 'helper', input: {} } },
      { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/caller.prompt.md', op: 'rethrow', input: { sku: 'b' } } },
    ]);
    assert.equal(crossRes.status, 0, crossRes.stderr);
    const out = parseLines(crossRes.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], {
      id: 1,
      invoke: { prompt: 'prompts/other_stock.prompt.md', op: 'take', input: { sku: 'a' } },
    });
    assert.deepEqual(out[2], { id: 1, result: 'caught:rel-ok' });
    // Undeclared op `helper` is rejected
    assert.deepEqual(out[3], { id: 2, error: { code: 'door-application-error' } });
    // Explicitly mapped KeyError subclass `MissingSku` maps cleanly to MISSING_SKU
    assert.equal(out[4].id, 3);
    assert.equal(out[4].error.code, 'MISSING_SKU');
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: stdlib folder safety, setup.imports alias, swap-before-errors, UTC strftime, fd-1 redirect, non-JSON isolation, and declared-only nested errors', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-isolation-'));
  try {
    // 1. Bare workspace folder named `csv` with no Python module inside must NOT shadow stdlib `csv`
    mkdirSync(join(dir, 'csv'));
    writeFileSync(join(dir, 'csv/notes.txt'), 'not a python package\n');

    // 2. Package with database swap (also aliased via setup.imports), prompt swap, and error module importing the swapped module
    mkdirSync(join(dir, 'pkg'));
    writeFileSync(join(dir, 'pkg/__init__.py'), '');
    writeFileSync(
      join(dir, 'pkg/db.py'),
      'def query(sql, params=()):\n    raise RuntimeError("real db must not run")\n',
    );
    writeFileSync(
      join(dir, 'pkg/swapped.py'),
      'def ask_sku(sku):\n    raise RuntimeError("real swapped must not run")\n',
    );
    writeFileSync(
      join(dir, 'pkg/errs.py'),
      [
        'import pkg.swapped',
        'SWAPPED_MARKER = getattr(pkg.swapped, "__file__", None)',
        'class MissingSku(Exception):',
        '    pass',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'pkg/app.py'),
      [
        'import csv, io, os, time',
        'import db_alias',
        'from pkg.errs import MissingSku, SWAPPED_MARKER',
        'from pkg.swapped import ask_sku',
        'def check_env():',
        '    os.write(1, b"raw-fd1-noise\\n")',
        '    rows = list(csv.reader(io.StringIO("a,b\\n1,2\\n")))',
        '    db_rows = db_alias.query("select 1 as n", [])',
        '    return {',
        '        "csv_ok": rows == [["a", "b"], ["1", "2"]],',
        '        "db_rows": db_rows,',
        '        "strftime": time.strftime("%Y-%m-%d"),',
        '        "tm_year": time.localtime().tm_year,',
        '        "swapped_before_errs": SWAPPED_MARKER is None,',
        '    }',
        'def non_json():',
        '    return object()',
        'def call_swapped(sku):',
        '    try:',
        '        return ask_sku(sku)',
        '    except MissingSku:',
        '        return "CAUGHT_MISSING_SKU"',
        '',
      ].join('\n'),
    );

    const setup = {
      fixed_time: '2026-11-01T00:15:00Z',
      imports: { db_alias: 'pkg/db.py' },
      modules: {
        'prompts/db.prompt.md': {
          file: 'pkg/db.py',
          operations: { query: ['sql', 'params'] },
          swap: { kind: 'database', resource: 'main', returns: { query: 'raw' } },
        },
        'prompts/swapped.prompt.md': {
          file: 'pkg/swapped.py',
          operations: { ask_sku: ['sku'] },
          swap: { kind: 'prompt', prompt: 'prompts/swapped.prompt.md' },
          errors: { MISSING_SKU: 'pkg/errs.py#MissingSku' },
        },
        'prompts/app.prompt.md': {
          file: 'pkg/app.py',
          operations: {
            check_env: [],
            non_json: [],
            call_swapped: ['sku'],
          },
          errors: { MISSING_SKU: 'pkg/errs.py#MissingSku' },
        },
      },
    };

    const frames = [
      { v: 'pdd.door.v2', setup },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'check_env', input: {} } },
      { id: 1, reply: { columns: ['n'], rows: [[1]] } },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/app.prompt.md', op: 'non_json', input: {} } },
      { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/app.prompt.md', op: 'call_swapped', input: { sku: 'tea' } } },
      { id: 3, error: { code: 'MISSING_SKU', declared: false } },
      { v: 'pdd.door.v2', id: 4, call: { prompt: 'prompts/app.prompt.md', op: 'call_swapped', input: { sku: 'tea' } } },
      { id: 4, error: { code: 'MISSING_SKU', declared: true } },
    ];
    const input = frames.map(f => JSON.stringify(f)).join('\n') + '\n';
    const res = spawnSync(PYTHON_BIN, [runner, '--root', dir, '.'], {
      cwd: dir,
      input,
      encoding: 'utf8',
      timeout: 15000,
      env: { ...process.env, TZ: 'America/Los_Angeles' },
    });
    assert.equal(res.status, 0, res.stderr);
    assert.match(res.stderr, /raw-fd1-noise/);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], {
      id: 1,
      port: { op: 'sql.local_query', args: { resource: 'main', sql: 'select 1 as n', params: [] } },
    });
    assert.deepEqual(out[2], {
      id: 1,
      result: {
        csv_ok: true,
        db_rows: { columns: ['n'], rows: [[1]] },
        strftime: '2026-11-01',
        tm_year: 2026,
        swapped_before_errs: true,
      },
    });
    assert.deepEqual(out[3], { id: 2, error: { code: 'door-application-error' } });
    assert.deepEqual(out[4], {
      id: 3,
      invoke: { prompt: 'prompts/swapped.prompt.md', op: 'ask_sku', input: { sku: 'tea' } },
    });
    assert.deepEqual(out[5], { id: 3, error: { code: 'door-application-error' } });
    assert.deepEqual(out[6], {
      id: 4,
      invoke: { prompt: 'prompts/swapped.prompt.md', op: 'ask_sku', input: { sku: 'tea' } },
    });
    assert.deepEqual(out[7], { id: 4, result: 'CAUGHT_MISSING_SKU' });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: JSON null rejected, positional-only params, shared alias identity, multi-arg error class, invocation-scoped ports, time.asctime, and package __init__ error re-export', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-alias-ports-'));
  try {
    // 1. JSON `null` frame must fail with door-invalid-frame (not exit 0 like EOF)
    writeFileSync(join(dir, 'simple.py'), 'def ping(): return "pong"\n');
    const nullRes = runPyDoor(dir, ['--root', dir, 'simple.py'], [
      { v: 'pdd.door.v2', setup: { file: 'simple.py' } },
      'null',
    ]);
    assert.notEqual(nullRes.status, 0);
    assert.match(nullRes.stderr, /door-invalid-frame/);

    // 2. Package with __init__.py importing error from swapped module, relative imports via alias,
    //    multi-arg error class, positional-only params, dataclass without future annotations leak,
    //    invocation-scoped ports, and consistent UTC time.asctime/localtime(time.time()).
    mkdirSync(join(dir, 'app'));
    writeFileSync(
      join(dir, 'app/__init__.py'),
      'from .swapped import MultiArgErr\nINIT_SAW_ERR_CLASS = isinstance(MultiArgErr, type)\n',
    );
    writeFileSync(join(dir, 'app/models.py'), 'VALUE = "rel-import-ok"\n');
    writeFileSync(
      join(dir, 'app/shared.py'),
      'from .models import VALUE\nCOUNTER = 0\ndef bump():\n    global COUNTER\n    COUNTER += 1\n    return (COUNTER, VALUE)\n',
    );
    writeFileSync(
      join(dir, 'app/swapped.py'),
      'class MultiArgErr(Exception):\n    def __init__(self, sku, qty):\n        super().__init__(f"{sku}:{qty}")\n        self.sku = sku\n        self.qty = qty\ndef check(sku):\n    raise MultiArgErr(sku, 1)\n',
    );
    writeFileSync(
      join(dir, 'app/main.py'),
      [
        'import time',
        'from dataclasses import dataclass',
        'import shared_alias',
        'import app.shared',
        'from app import INIT_SAW_ERR_CLASS',
        'from app.swapped import MultiArgErr, check',
        '@dataclass',
        'class Item:',
        '    sku: str',
        'SAVED_PORTS = None',
        'def pos_only(name, /, greeting="Hi"):',
        '    return f"{greeting} {name}"',
        'def run_checks(ports):',
        '    global SAVED_PORTS',
        '    SAVED_PORTS = ports',
        '    a = shared_alias.bump()',
        '    b = app.shared.bump()',
        '    try:',
        '        check("tea")',
        '        caught = False',
        '    except MultiArgErr:',
        '        caught = True',
        '    return {',
        '        "init_saw_err": INIT_SAW_ERR_CLASS,',
        '        "same_module": shared_alias is app.shared,',
        '        "bumps": [list(a), list(b)],',
        '        "caught_multi_arg": caught,',
        '        "ann_is_type": Item.__annotations__["sku"] is str,',
        '        "asctime": time.asctime(),',
        '        "localtime_eq": list(time.localtime())[:6] == list(time.localtime(time.time()))[:6],',
        '    }',
        'def reuse_old_port():',
        '    SAVED_PORTS.call("clock.now", {})',
        '    return "should-not-succeed"',
        '',
      ].join('\n'),
    );

    const setup = {
      fixed_time: '2026-11-01T00:15:00Z',
      imports: { shared_alias: 'app/shared.py' },
      modules: {
        'prompts/swapped.prompt.md': {
          file: 'app/swapped.py',
          operations: { check: ['sku'] },
          swap: { kind: 'prompt', prompt: 'prompts/swapped.prompt.md' },
          errors: { MULTI_ERR: 'app/swapped.py#MultiArgErr' },
        },
        'prompts/main.prompt.md': {
          file: 'app/main.py',
          operations: {
            pos_only: ['name', 'greeting'],
            run_checks: [],
            reuse_old_port: [],
          },
          errors: { MULTI_ERR: 'app/swapped.py#MultiArgErr' },
        },
      },
    };
    const res = runPyDoor(
      dir,
      ['--root', dir, '.'],
      [
        { v: 'pdd.door.v2', setup },
        { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/main.prompt.md', op: 'pos_only', input: { name: 'Ada' } } },
        { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/main.prompt.md', op: 'run_checks', input: {} } },
        { id: 2, error: { code: 'MULTI_ERR', declared: true } },
        { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/main.prompt.md', op: 'reuse_old_port', input: {} } },
      ],
      { TZ: 'America/Los_Angeles' },
    );
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], { id: 1, result: 'Hi Ada' });
    assert.deepEqual(out[2], {
      id: 2,
      invoke: { prompt: 'prompts/swapped.prompt.md', op: 'check', input: { sku: 'tea' } },
    });
    assert.deepEqual(out[3], {
      id: 2,
      result: {
        init_saw_err: true,
        same_module: true,
        bumps: [[1, 'rel-import-ok'], [2, 'rel-import-ok']],
        caught_multi_arg: true,
        ann_is_type: true,
        asctime: 'Sun Nov  1 00:15:00 2026',
        localtime_eq: true,
      },
    });
    // Stale port from call 2 must fail closed instead of issuing an action under call 3
    assert.deepEqual(out[4], { id: 3, error: { code: 'door-application-error' } });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: async-to-async re-entry keeps port context, alternate import hits swap, leading underscore error code works, and broken wire blocks follow-up exchanges', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-async-reentry-'));
  try {
    mkdirSync(join(dir, 'pkg'));
    writeFileSync(join(dir, 'pkg/__init__.py'), '');
    writeFileSync(
      join(dir, 'pkg/db.py'),
      'def query(sql, params=()):\n    raise RuntimeError("real db must not run")\n',
    );
    writeFileSync(
      join(dir, 'pkg/callee.py'),
      'async def inner(ports):\n    return await _tick(ports)\nasync def _tick(ports):\n    return ports.call("clock.now", {})\n',
    );
    writeFileSync(
      join(dir, 'pkg/caller.py'),
      [
        'import db',
        'async def outer(ports):',
        '    rows = db.query("select 1 as n", [])',
        '    t = ports.invoke("prompts/callee.prompt.md", "inner", {})',
        '    return {"rows": rows, "time": t}',
        'def swallow_bad_reply(ports):',
        '    try:',
        '        ports.call("clock.now", {})',
        '    except BaseException:',
        '        pass',
        '    try:',
        '        ports.call("clock.now", {})',
        '    except BaseException:',
        '        pass',
        '    return "swallowed"',
        'class UnderscoreErr(Exception):',
        '    code = "_OUT_OF_STOCK"',
        'def leading_underscore():',
        '    raise UnderscoreErr("_OUT_OF_STOCK")',
        '',
      ].join('\n'),
    );

    const setup = {
      declared_errors: ['_OUT_OF_STOCK'],
      modules: {
        'prompts/db.prompt.md': {
          file: 'pkg/db.py',
          operations: { query: ['sql', 'params'] },
          swap: { kind: 'database', resource: 'main', returns: { query: 'raw' } },
        },
        'prompts/callee.prompt.md': {
          file: 'pkg/callee.py',
          operations: { inner: [] },
        },
        'prompts/caller.prompt.md': {
          file: 'pkg/caller.py',
          operations: { outer: [], swallow_bad_reply: [], leading_underscore: [] },
        },
      },
    };

    // 1. Async-to-async re-entry with port call + alternate bare `import db` hitting pkg/db.py swap + _OUT_OF_STOCK
    const res = runPyDoor(dir, ['--root', dir, 'pkg'], [
      { v: 'pdd.door.v2', setup },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/caller.prompt.md', op: 'outer', input: {} } },
      { id: 1, reply: { columns: ['n'], rows: [[7]] } },
      // Re-entrant call into async inner() while outer() is awaiting invoke
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/callee.prompt.md', op: 'inner', input: {} } },
      { id: 2, reply: '2026-11-01T00:00:00Z' },
      { id: 1, invoke_result: '2026-11-01T00:00:00Z' },
      { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/caller.prompt.md', op: 'leading_underscore', input: {} } },
    ]);
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], {
      id: 1,
      port: { op: 'sql.local_query', args: { resource: 'main', sql: 'select 1 as n', params: [] } },
    });
    assert.deepEqual(out[2], {
      id: 1,
      invoke: { prompt: 'prompts/callee.prompt.md', op: 'inner', input: {} },
    });
    assert.deepEqual(out[3], { id: 2, port: { op: 'clock.now', args: {} } });
    assert.deepEqual(out[4], { id: 2, result: '2026-11-01T00:00:00Z' });
    assert.deepEqual(out[5], { id: 1, result: { rows: { columns: ['n'], rows: [[7]] }, time: '2026-11-01T00:00:00Z' } });
    assert.deepEqual(out[6], { id: 3, error: { code: '_OUT_OF_STOCK' } });

    // 2. Swallowing a malformed Host reply must NOT emit a second port frame or succeed
    const brokenRes = runPyDoor(dir, ['--root', dir, 'pkg'], [
      { v: 'pdd.door.v2', setup },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/caller.prompt.md', op: 'swallow_bad_reply', input: {} } },
      { id: 999, reply: 'wrong-id' },
    ]);
    assert.notEqual(brokenRes.status, 0);
    assert.match(brokenRes.stderr, /door-invalid-frame/);
    const brokenOut = parseLines(brokenRes.stdout);
    // Only setup_ok + the single first port frame (NO second port frame and NO call result)
    assert.equal(brokenOut.length, 2);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: positional-only ports, null metadata rejection, configured dispatch, CancelledError, sub-second UTC date', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-dispatch-clock-'));
  try {
    mkdirSync(join(dir, 'pkg'), { recursive: true });
    writeFileSync(join(dir, 'pkg', '__init__.py'), '');
    writeFileSync(
      join(dir, 'pkg', 'app.py'),
      [
        'import asyncio',
        'import datetime',
        'import time',
        '',
        'def now_pos_only(ports, /):',
        '    return ports.call("clock.now", {})',
        '',
        'async def cancelled():',
        '    raise asyncio.CancelledError()',
        '',
        'def clock_dates():',
        '    return {',
        '        "gmtime": time.strftime("%Y-%m-%d", time.gmtime()),',
        '        "strftime_default": time.strftime("%Y-%m-%d"),',
        '        "dt": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),',
        '        "today": datetime.date.today().isoformat(),',
        '    }',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'pkg', 'router.py'),
      [
        'def dispatch(prompt, op, input_data, ports):',
        '    return {"prompt": prompt, "op": op, "sku": input_data.get("sku"), "ts": ports.call("clock.now", {})}',
        '',
      ].join('\n'),
    );

    // 1. Explicit null for operations / errors must fail closed with door-invalid-setup
    for (const badField of [{ operations: null }, { errors: null }]) {
      const badRes = runPyDoor(dir, ['--root', dir, 'pkg'], [
        {
          v: 'pdd.door.v2',
          setup: {
            modules: {
              'prompts/app.prompt.md': { file: 'pkg/app.py', ...badField },
            },
          },
        },
      ]);
      assert.notEqual(badRes.status, 0);
      assert.match(badRes.stderr, /door-invalid-frame/);
    }

    // 2. Positional-only ports (empty declared ops), configured-module dispatch(), CancelledError
    //    keeping persistent process alive, and 2026-01-01T23:59:59.999999999Z UTC date consistency
    const setup = {
      fixed_time: '2026-01-01T23:59:59.999999999Z',
      modules: {
        'prompts/app.prompt.md': {
          file: 'pkg/app.py',
          operations: { now_pos_only: [], cancelled: [], clock_dates: [] },
        },
        'prompts/router.prompt.md': {
          file: 'pkg/router.py',
          operations: { quote: ['sku'] },
        },
      },
    };
    const res = runPyDoor(dir, ['--root', dir, 'pkg'], [
      { v: 'pdd.door.v2', setup },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'now_pos_only', input: {} } },
      { id: 1, reply: '2026-01-01T23:59:59.999999999Z' },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/router.prompt.md', op: 'quote', input: { sku: 'A1' } } },
      { id: 2, reply: '2026-01-01T23:59:59.999999999Z' },
      { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/app.prompt.md', op: 'cancelled', input: {} } },
      { v: 'pdd.door.v2', id: 4, call: { prompt: 'prompts/app.prompt.md', op: 'clock_dates', input: {} } },
    ]);
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], { id: 1, port: { op: 'clock.now', args: {} } });
    assert.deepEqual(out[2], { id: 1, result: '2026-01-01T23:59:59.999999999Z' });
    assert.deepEqual(out[3], { id: 2, port: { op: 'clock.now', args: {} } });
    assert.deepEqual(out[4], {
      id: 2,
      result: {
        prompt: 'prompts/router.prompt.md',
        op: 'quote',
        sku: 'A1',
        ts: '2026-01-01T23:59:59.999999999Z',
      },
    });
    assert.deepEqual(out[5], { id: 3, error: { code: 'door-application-error' } });
    assert.deepEqual(out[6], {
      id: 4,
      result: {
        gmtime: '2026-01-01',
        strftime_default: '2026-01-01',
        dt: '2026-01-01',
        today: '2026-01-01',
      },
    });

    // 3. Single-module mode with positional-only `ports` and no declared params
    const singleRes = runPyDoor(dir, ['--root', dir, 'pkg'], [
      { v: 'pdd.door.v2', setup: { file: 'pkg/app.py', export: 'now_pos_only' } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'p', op: 'now_pos_only', input: {} } },
      { id: 1, reply: '2026-01-01T00:00:00Z' },
    ]);
    assert.equal(singleRes.status, 0, singleRes.stderr);
    const singleOut = parseLines(singleRes.stdout);
    assert.deepEqual(singleOut[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(singleOut[1], { id: 1, port: { op: 'clock.now', args: {} } });
    assert.deepEqual(singleOut[2], { id: 1, result: '2026-01-01T00:00:00Z' });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: identity import alias, keyword-only structured ports, CancelledError with declared msg, and time.time() midnight consistency', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-identity-midnight-'));
  try {
    writeFileSync(
      join(dir, 'helper.py'),
      [
        'def tag(x):',
        '    return f"helper:{x}"',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'app.py'),
      [
        'import asyncio',
        'import datetime',
        'import time',
        'import helper',
        '',
        'def run(payload, *, ports):',
        '    ts = ports.call("clock.now", {})',
        '    return {"sku": payload["sku"], "tag": helper.tag(payload["sku"]), "ts": ts}',
        '',
        'async def cancelled_declared_msg():',
        '    raise asyncio.CancelledError("CANCELLED")',
        '',
        'def all_clock_dates():',
        '    now_f = time.time()',
        '    return {',
        '        "gmtime_noarg": time.strftime("%Y-%m-%d", time.gmtime()),',
        '        "gmtime_time": time.strftime("%Y-%m-%d", time.gmtime(now_f)),',
        '        "localtime_time": time.strftime("%Y-%m-%d", time.localtime(now_f)),',
        '        "dt_fromts": datetime.datetime.fromtimestamp(now_f, datetime.timezone.utc).strftime("%Y-%m-%d"),',
        '        "dt_now": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),',
        '        "date_today": datetime.date.today().isoformat(),',
        '    }',
        '',
      ].join('\n'),
    );

    const setup = {
      fixed_time: '2026-01-01T23:59:59.999999999Z',
      declared_errors: ['CANCELLED'],
      imports: { helper: 'helper.py' },
      modules: {
        'prompts/app.prompt.md': {
          file: 'app.py',
          operations: {
            run: [],
            cancelled_declared_msg: [],
            all_clock_dates: [],
          },
        },
      },
    };
    const res = runPyDoor(dir, ['--root', dir, dir], [
      { v: 'pdd.door.v2', setup },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'run', input: { sku: 'tea' } } },
      { id: 1, reply: '2026-01-01T23:59:59.999999999Z' },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/app.prompt.md', op: 'cancelled_declared_msg', input: {} } },
      { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/app.prompt.md', op: 'all_clock_dates', input: {} } },
    ]);
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], { id: 1, port: { op: 'clock.now', args: {} } });
    assert.deepEqual(out[2], {
      id: 1,
      result: { sku: 'tea', tag: 'helper:tea', ts: '2026-01-01T23:59:59.999999999Z' },
    });
    assert.deepEqual(out[3], { id: 2, error: { code: 'door-application-error' } });
    assert.deepEqual(out[4], {
      id: 3,
      result: {
        gmtime_noarg: '2026-01-01',
        gmtime_time: '2026-01-01',
        localtime_time: '2026-01-01',
        dt_fromts: '2026-01-01',
        dt_now: '2026-01-01',
        date_today: '2026-01-01',
      },
    });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: structured-input preserves default param without injecting ports, configured execute fallback, broken __str__ containment, and UTC date.fromtimestamp', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-defaults-dates-'));
  try {
    writeFileSync(
      join(dir, 'app.py'),
      [
        'import datetime',
        'import time',
        '',
        'class BrokenStrError(Exception):',
        '    code = "BROKEN_STR"',
        '    def __str__(self):',
        '        raise ValueError("cannot format")',
        '',
        'def run_default(payload, suffix="!"):',
        '    return f"{payload[\'sku\']}{suffix}"',
        '',
        'def bad_str():',
        '    raise BrokenStrError()',
        '',
        'def utc_dates():',
        '    return {',
        '        "today": datetime.date.today().isoformat(),',
        '        "fromts": datetime.date.fromtimestamp(time.time()).isoformat(),',
        '    }',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'exec_mod.py'),
      [
        'def execute(payload, ports):',
        '    return {"sku": payload["sku"], "ts": ports.call("clock.now", {})}',
        '',
      ].join('\n'),
    );

    const setup = {
      fixed_time: '2026-01-02T00:15:00Z',
      declared_errors: ['BROKEN_STR'],
      modules: {
        'prompts/app.prompt.md': {
          file: 'app.py',
          operations: { run_default: [], bad_str: [], utc_dates: [] },
        },
        'prompts/exec.prompt.md': {
          file: 'exec_mod.py',
          operations: { quote: ['sku'] },
        },
      },
    };
    // Run with TZ=America/Los_Angeles so local date would be 2026-01-01 if date.fromtimestamp used local TZ!
    const res = runPyDoor(
      dir,
      ['--root', dir, dir],
      [
        { v: 'pdd.door.v2', setup },
        { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'run_default', input: { sku: 'tea' } } },
        { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/exec.prompt.md', op: 'quote', input: { sku: 'chai' } } },
        { id: 2, reply: '2026-01-02T00:15:00Z' },
        { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/app.prompt.md', op: 'bad_str', input: {} } },
        { v: 'pdd.door.v2', id: 4, call: { prompt: 'prompts/app.prompt.md', op: 'utc_dates', input: {} } },
      ],
      { TZ: 'America/Los_Angeles' },
    );
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], { id: 1, result: 'tea!' });
    assert.deepEqual(out[2], { id: 2, port: { op: 'clock.now', args: {} } });
    assert.deepEqual(out[3], { id: 2, result: { sku: 'chai', ts: '2026-01-02T00:15:00Z' } });
    assert.deepEqual(out[4], { id: 3, error: { code: 'door-application-error' } });
    assert.deepEqual(out[5], { id: 4, result: { today: '2026-01-02', fromts: '2026-01-02' } });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: structured-input preserves default before ports, empty-param prompt swap accepts structured input, and cyclic non-identity alias succeeds', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-cyclic-alias-'));
  try {
    writeFileSync(
      join(dir, 'shared.py'),
      [
        'VALUE = 42',
        'import other',
        'def combined():',
        '    return other.read_shared()',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'other.py'),
      [
        'import shared_alias',
        'def read_shared():',
        '    return shared_alias.VALUE',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'pricing.py'),
      [
        'def quote(payload):',
        '    return {"real": payload}',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'app.py'),
      [
        'import shared_alias',
        'import pricing',
        '',
        'def run_default_and_ports(payload, suffix="!", ports=None):',
        '    ts = ports.call("clock.now", {}) if ports is not None else None',
        '    quoted = pricing.quote({"sku": payload["sku"]})',
        '    return {"sku": payload["sku"], "suffix": suffix, "ts": ts, "quoted": quoted, "shared": shared_alias.combined()}',
        '',
      ].join('\n'),
    );

    const setup = {
      imports: { shared_alias: 'shared.py' },
      modules: {
        'prompts/pricing.prompt.md': {
          file: 'pricing.py',
          operations: { quote: [] },
          swap: { kind: 'prompt', prompt: 'prompts/pricing.prompt.md' },
        },
        'prompts/app.prompt.md': {
          file: 'app.py',
          operations: { run_default_and_ports: [] },
        },
      },
    };
    const res = runPyDoor(dir, ['--root', dir, dir], [
      { v: 'pdd.door.v2', setup },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'run_default_and_ports', input: { sku: 'tea' } } },
      { id: 1, reply: '2026-01-02T00:00:00Z' },
      { id: 1, invoke_result: { price: 9 } },
    ]);
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], { id: 1, port: { op: 'clock.now', args: {} } });
    assert.deepEqual(out[2], { id: 1, invoke: { prompt: 'prompts/pricing.prompt.md', op: 'quote', input: { sku: 'tea' } } });
    assert.deepEqual(out[3], {
      id: 1,
      result: {
        sku: 'tea',
        suffix: '!',
        ts: '2026-01-02T00:00:00Z',
        quoted: { price: 9 },
        shared: 42,
      },
    });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: structured execute/single-file params, mixed same-file fails closed, ./ paths, naive UTC timestamp, CancelledError in __str__', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-structured-tz-'));
  try {
    mkdirSync(join(dir, 'pkg'), { recursive: true });
    writeFileSync(join(dir, 'pkg', 'helper.py'), 'VALUE = 7\n');
    const appSrc = [
      'import asyncio',
      'import datetime',
      'import time',
      'from pkg.helper import VALUE',
      '',
      'class CancelStrError(Exception):',
      '    code = "CANCEL_STR"',
      '    def __str__(self):',
      '        raise asyncio.CancelledError()',
      '',
      'def echo(payload):',
      '    return payload',
      '',
      'def greet(name, greeting="Hello"):',
      '    return f"{greeting}, {name}!"',
      '',
      'def execute(payload):',
      '    return {"via_execute": payload, "v": VALUE}',
      '',
      'def timestamps():',
      '    t = time.time()',
      '    return [',
      '        int(t),',
      '        int(datetime.datetime.now().timestamp()),',
      '        int(datetime.datetime.utcnow().timestamp()),',
      '        int(datetime.datetime.today().timestamp()),',
      '        int(datetime.datetime.fromtimestamp(t).timestamp()),',
      '        int(datetime.datetime.utcfromtimestamp(t).timestamp()),',
      '    ]',
      '',
      'def cancel_in_str():',
      '    raise CancelStrError()',
      '',
    ].join('\n');
    writeFileSync(join(dir, 'app.py'), appSrc);

    // 1. Any mixed callable + swap on the same file (overlapping OR disjoint) fails closed at setup.
    for (const opsB of [{ echo: [] }, { other_op: ['sku'] }]) {
      const conflictRes = runPyDoor(dir, ['--root', dir, dir], [
        {
          v: 'pdd.door.v2',
          setup: {
            modules: {
              'prompts/a.prompt.md': { file: 'app.py', operations: { echo: [] } },
              'prompts/b.prompt.md': {
                file: 'app.py',
                operations: opsB,
                swap: { kind: 'prompt', prompt: 'prompts/b.prompt.md' },
              },
            },
          },
        },
      ]);
      assert.notEqual(conflictRes.status, 0);
      assert.match(conflictRes.stderr, /door-invalid-frame/);
    }

    // 2. Configured-module mode with `./` relative paths, `execute` fallback preserving `{"payload": ...}`,
    //    naive `datetime.now().timestamp()` matching `time.time()` under non-UTC TZ,
    //    and CancelledError raised inside `__str__` contained without killing the process.
    const setup = {
      file_hashes: {
        './app.py': sha256(appSrc),
        './pkg/helper.py': sha256('VALUE = 7\n'),
      },
      fixed_time: '2026-01-02T00:15:00Z',
      declared_errors: ['CANCEL_STR'],
      modules: {
        './prompts/app.prompt.md': {
          file: './app.py',
          operations: { echo: [], fallback_op: ['sku'], timestamps: [], cancel_in_str: [] },
        },
      },
    };
    const res = runPyDoor(
      dir,
      ['--root', dir, dir],
      [
        { v: 'pdd.door.v2', setup },
        { v: 'pdd.door.v2', id: 1, call: { prompt: './prompts/app.prompt.md', op: 'echo', input: { payload: { sku: 'tea' } } } },
        { v: 'pdd.door.v2', id: 2, call: { prompt: './prompts/app.prompt.md', op: 'fallback_op', input: { payload: { sku: 'tea' } } } },
        { v: 'pdd.door.v2', id: 3, call: { prompt: './prompts/app.prompt.md', op: 'timestamps', input: {} } },
        { v: 'pdd.door.v2', id: 4, call: { prompt: './prompts/app.prompt.md', op: 'cancel_in_str', input: {} } },
        { v: 'pdd.door.v2', id: 5, call: { prompt: './prompts/app.prompt.md', op: 'echo', input: { ok: true } } },
      ],
      { TZ: 'America/Los_Angeles' },
    );
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], { id: 1, result: { payload: { sku: 'tea' } } });
    assert.deepEqual(out[2], { id: 2, result: { via_execute: { payload: { sku: 'tea' } }, v: 7 } });
    assert.deepEqual(out[3], {
      id: 3,
      result: [1767312900, 1767312900, 1767312900, 1767312900, 1767312900, 1767312900],
    });
    assert.deepEqual(out[4], { id: 4, error: { code: 'door-application-error' } });
    assert.deepEqual(out[5], { id: 5, result: { ok: true } });

    // 3. Single-file mode with Host-default `params: []` preserves `{"payload": ...}` for `echo(payload)`
    //    AND binds named params for `greet(name, greeting="Hello")`!
    const singleRes = runPyDoor(dir, ['--root', dir, join(dir, 'app.py')], [
      { v: 'pdd.door.v2', setup: { file: './app.py', export: 'echo', params: [] } },
      { v: 'pdd.door.v2', id: 1, call: { op: 'echo', input: { payload: { sku: 'tea' } } } },
      { v: 'pdd.door.v2', id: 2, call: { op: 'greet', input: { name: 'Ada' } } },
      { v: 'pdd.door.v2', id: 3, call: { op: 'missing_op', input: { payload: { sku: 'chai' } } } },
    ]);
    assert.equal(singleRes.status, 0, singleRes.stderr);
    const singleOut = parseLines(singleRes.stdout);
    assert.deepEqual(singleOut[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(singleOut[1], { id: 1, result: { payload: { sku: 'tea' } } });
    assert.deepEqual(singleOut[2], { id: 2, result: 'Hello, Ada!' });
    assert.deepEqual(singleOut[3], { id: 3, result: { payload: { sku: 'chai' } } });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test('door-v2-py: shared module identity across search roots, async prompt/db swaps, and custom error constructors rejecting wire strings', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-dedup-async-err-'));
  try {
    mkdirSync(join(dir, 'pkg'), { recursive: true });
    writeFileSync(join(dir, 'pkg', '__init__.py'), '');
    writeFileSync(
      join(dir, 'pkg', 'coupon.py'),
      [
        'used = False',
        '',
        'def redeem():',
        '    global used',
        '    if used:',
        '        return 0',
        '    used = True',
        '    return 3',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'pkg', 'basket.py'),
      [
        'from coupon import redeem',
        '',
        'def discount():',
        '    return redeem()',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'pkg', 'pricing.py'),
      [
        'class MissingItem(Exception):',
        '    def __init__(self, item):',
        '        super().__init__(item.sku)',
        '',
        'async def quote(lines):',
        '    return 10',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'pkg', 'db.py'),
      [
        'async def query(sql, params=()):',
        '    raise RuntimeError("real db must not run")',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'pkg', 'checkout.py'),
      [
        'from pkg.pricing import MissingItem, quote',
        'from pkg.db import query',
        '',
        'async def run(lines):',
        '    rows = await query("select 1 as n", [])',
        '    try:',
        '        price = await quote(lines)',
        '        return {"price": price, "rows": rows}',
        '    except MissingItem as err:',
        '        return {"caught": True, "code": getattr(err, "code", None), "rows": rows}',
        '',
      ].join('\n'),
    );

    const setup = {
      modules: {
        'prompts/basket.prompt.md': { file: 'pkg/basket.py', operations: { discount: [] } },
        'prompts/coupon.prompt.md': { file: 'pkg/coupon.py', operations: { redeem: [] } },
        'prompts/pricing.prompt.md': {
          file: 'pkg/pricing.py',
          operations: { quote: ['lines'] },
          swap: { kind: 'prompt', prompt: 'prompts/pricing.prompt.md' },
          errors: { MISSING_ITEM: 'pkg/pricing.py#MissingItem' },
        },
        'prompts/db.prompt.md': {
          file: 'pkg/db.py',
          operations: { query: ['sql', 'params'] },
          swap: { kind: 'database', resource: 'main', returns: { query: 'raw' } },
        },
        'prompts/checkout.prompt.md': {
          file: 'pkg/checkout.py',
          operations: { run: ['lines'] },
          errors: { MISSING_ITEM: 'pkg/pricing.py#MissingItem' },
        },
      },
      declared_errors: ['MISSING_ITEM'],
    };

    const res = runPyDoor(dir, ['--root', dir, 'pkg'], [
      { v: 'pdd.door.v2', setup },
      // 1. Call basket.discount (imports bare `coupon`), then coupon.redeem (`pkg.coupon`): must share state!
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/basket.prompt.md', op: 'discount', input: {} } },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/coupon.prompt.md', op: 'redeem', input: {} } },
      // 2. Call async checkout awaiting swapped async db.query + async pricing.quote (success)
      { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/checkout.prompt.md', op: 'run', input: { lines: ['tea'] } } },
      { id: 3, reply: { columns: ['n'], rows: [[1]] } },
      { id: 3, invoke_result: 10 },
      // 3. Call async checkout where swapped pricing.quote returns declared MISSING_ITEM whose __init__ raises AttributeError on str
      { v: 'pdd.door.v2', id: 4, call: { prompt: 'prompts/checkout.prompt.md', op: 'run', input: { lines: ['none'] } } },
      { id: 4, reply: { columns: ['n'], rows: [[2]] } },
      { id: 4, error: { code: 'MISSING_ITEM', declared: true } },
    ]);
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], { id: 1, result: 3 });
    assert.deepEqual(out[2], { id: 2, result: 0 });
    assert.deepEqual(out[3], {
      id: 3,
      port: { op: 'sql.local_query', args: { resource: 'main', sql: 'select 1 as n', params: [] } },
    });
    assert.deepEqual(out[4], {
      id: 3,
      invoke: { prompt: 'prompts/pricing.prompt.md', op: 'quote', input: { lines: ['tea'] } },
    });
    assert.deepEqual(out[5], { id: 3, result: { price: 10, rows: { columns: ['n'], rows: [[1]] } } });
    assert.deepEqual(out[6], {
      id: 4,
      port: { op: 'sql.local_query', args: { resource: 'main', sql: 'select 1 as n', params: [] } },
    });
    assert.deepEqual(out[7], {
      id: 4,
      invoke: { prompt: 'prompts/pricing.prompt.md', op: 'quote', input: { lines: ['none'] } },
    });
    assert.deepEqual(out[8], { id: 4, result: { caught: true, code: 'MISSING_ITEM', rows: { columns: ['n'], rows: [[2]] } } });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test('door-v2-py: concurrent asyncio.to_thread port serialization, pinned unhashed async swaps, and multi-param execute fallback binding', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-threads-pinned-async-exec-'));
  try {
    mkdirSync(join(dir, 'pkg'), { recursive: true });
    writeFileSync(join(dir, 'pkg', '__init__.py'), '');
    writeFileSync(
      join(dir, 'pkg', 'db.py'),
      'async def query(sql, params=()):\n    raise RuntimeError("real db must not run")\n',
    );
    writeFileSync(
      join(dir, 'pkg', 'pricing.py'),
      'async def quote(lines):\n    return 0\n',
    );
    const appSrc = [
      'import asyncio',
      'from pkg.db import query',
      'from pkg.pricing import quote',
      '',
      'async def concurrent_and_pinned_async(ports):',
      '    # Two concurrent to_thread port calls must serialize on the wire without swapping replies',
      '    a, b = await asyncio.gather(',
      '        asyncio.to_thread(ports.call, "key-value.get", {"key": "A"}),',
      '        asyncio.to_thread(ports.call, "key-value.get", {"key": "B"}),',
      '    )',
      '    rows = await query("select 1 as n", [])',
      '    price = await quote(["tea"])',
      '    return {"a": a, "b": b, "rows": rows, "price": price}',
      '',
    ].join('\n');
    writeFileSync(join(dir, 'pkg', 'app.py'), appSrc);
    const execSrc = [
      'def execute(sku, qty=1):',
      '    return {"sku": sku, "qty": qty}',
      '',
    ].join('\n');
    writeFileSync(join(dir, 'pkg', 'exec_named.py'), execSrc);

    // Pin ONLY the executed modules (`app.py` and `exec_named.py`); leave swapped `db.py` and `pricing.py` unhashed!
    const setup = {
      file_hashes: {
        'pkg/app.py': sha256(appSrc),
        'pkg/exec_named.py': sha256(execSrc),
      },
      modules: {
        'prompts/app.prompt.md': {
          file: 'pkg/app.py',
          operations: { concurrent_and_pinned_async: [] },
        },
        'prompts/db.prompt.md': {
          file: 'pkg/db.py',
          operations: { query: ['sql', 'params'] },
          swap: { kind: 'database', resource: 'main', returns: { query: 'raw' } },
        },
        'prompts/pricing.prompt.md': {
          file: 'pkg/pricing.py',
          operations: { quote: ['lines'] },
          swap: { kind: 'prompt', prompt: 'prompts/pricing.prompt.md' },
        },
        'prompts/exec_named.prompt.md': {
          file: 'pkg/exec_named.py',
          operations: { place: ['sku', 'qty'] },
        },
      },
    };

    const res = runPyDoor(dir, ['--root', dir, 'pkg'], [
      { v: 'pdd.door.v2', setup },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'concurrent_and_pinned_async', input: {} } },
      { id: 1, reply: 'val-1' },
      { id: 1, reply: 'val-2' },
      { id: 1, reply: { columns: ['n'], rows: [[9]] } },
      { id: 1, invoke_result: 15 },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/exec_named.prompt.md', op: 'place', input: { sku: 'tea', qty: 3 } } },
    ]);
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    const firstKey = out[1].port.args.key;
    const secondKey = out[2].port.args.key;
    assert.deepEqual([firstKey, secondKey].sort(), ['A', 'B']);
    assert.deepEqual(out[3], {
      id: 1,
      port: { op: 'sql.local_query', args: { resource: 'main', sql: 'select 1 as n', params: [] } },
    });
    assert.deepEqual(out[4], {
      id: 1,
      invoke: { prompt: 'prompts/pricing.prompt.md', op: 'quote', input: { lines: ['tea'] } },
    });
    const expectedA = firstKey === 'A' ? 'val-1' : 'val-2';
    const expectedB = firstKey === 'A' ? 'val-2' : 'val-1';
    assert.deepEqual(out[5], {
      id: 1,
      result: { a: expectedA, b: expectedB, rows: { columns: ['n'], rows: [[9]] }, price: 15 },
    });
    assert.deepEqual(out[6], { id: 2, result: { sku: 'tea', qty: 3 } });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test('door-v2-py: explicit undeclared error.code blocks message fallback, and custom async database ops (fetch) are awaitable', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-code-fallback-async-db-'));
  try {
    mkdirSync(join(dir, 'pkg'), { recursive: true });
    writeFileSync(join(dir, 'pkg', '__init__.py'), '');
    writeFileSync(
      join(dir, 'pkg', 'db.py'),
      [
        'def query(sql, params=()):',
        '    raise RuntimeError("real db must not run")',
        '',
        'async def fetch(sql, params=()):',
        '    raise RuntimeError("real db must not run")',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'pkg', 'app.py'),
      [
        'from pkg.db import fetch, query',
        '',
        'class ApplicationFailure(Exception):',
        '    code = "INTERNAL_FAILURE"',
        '',
        'async def fetch_and_query():',
        '    r1 = await fetch("select 1 as a", [])',
        '    r2 = query("select 2 as b", [])',
        '    return {"fetched": r1, "queried": r2}',
        '',
        'def fail_with_explicit_code():',
        '    raise ApplicationFailure("OUT_OF_STOCK")',
        '',
      ].join('\n'),
    );

    const setup = {
      declared_errors: ['OUT_OF_STOCK'],
      modules: {
        'prompts/db.prompt.md': {
          file: 'pkg/db.py',
          operations: { fetch: ['sql', 'params'], query: ['sql', 'params'] },
          swap: { kind: 'database', resource: 'main', returns: { fetch: 'raw', query: 'raw' } },
        },
        'prompts/app.prompt.md': {
          file: 'pkg/app.py',
          operations: { fetch_and_query: [], fail_with_explicit_code: [] },
        },
      },
    };
    const res = runPyDoor(dir, ['--root', dir, 'pkg'], [
      { v: 'pdd.door.v2', setup },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'fetch_and_query', input: {} } },
      { id: 1, reply: { columns: ['a'], rows: [[1]] } },
      { id: 1, reply: { columns: ['b'], rows: [[2]] } },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/app.prompt.md', op: 'fail_with_explicit_code', input: {} } },
    ]);
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], {
      id: 1,
      port: { op: 'sql.local_query', args: { resource: 'main', sql: 'select 1 as a', params: [] } },
    });
    assert.deepEqual(out[2], {
      id: 1,
      port: { op: 'sql.local_query', args: { resource: 'main', sql: 'select 2 as b', params: [] } },
    });
    assert.deepEqual(out[3], {
      id: 1,
      result: { fetched: { columns: ['a'], rows: [[1]] }, queried: { columns: ['b'], rows: [[2]] } },
    });
    // Explicit undeclared code="INTERNAL_FAILURE" MUST NOT fall back to message "OUT_OF_STOCK"!
    assert.deepEqual(out[4], { id: 2, error: { code: 'door-application-error' } });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test('door-v2-py: RuntimeError/StopIteration with declared message fail closed, and dotted async substitutions (pkg.pricing) are awaitable', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-runtime-err-dotted-async-'));
  try {
    mkdirSync(join(dir, 'pkg'), { recursive: true });
    writeFileSync(join(dir, 'pkg', '__init__.py'), '');
    writeFileSync(
      join(dir, 'pkg', 'pricing.py'),
      'async def quote(payload):\n    return 0\n',
    );
    writeFileSync(
      join(dir, 'pkg', 'app.py'),
      [
        'from pkg import pricing',
        '',
        'async def run_dotted():',
        '    return await pricing.quote({"sku": "tea"})',
        '',
        'def raise_runtime():',
        '    raise RuntimeError("OUT_OF_STOCK")',
        '',
        'def raise_stop_iter():',
        '    raise StopIteration("OUT_OF_STOCK")',
        '',
      ].join('\n'),
    );

    const setup = {
      declared_errors: ['OUT_OF_STOCK'],
      substitutions: {
        'pkg.pricing': { kind: 'prompt', prompt: 'prompts/pricing.prompt.md' },
      },
      modules: {
        'prompts/app.prompt.md': {
          file: 'pkg/app.py',
          operations: { run_dotted: [], raise_runtime: [], raise_stop_iter: [] },
        },
      },
    };
    const res = runPyDoor(dir, ['--root', dir, 'pkg'], [
      { v: 'pdd.door.v2', setup },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'run_dotted', input: {} } },
      { id: 1, invoke_result: 12 },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/app.prompt.md', op: 'raise_runtime', input: {} } },
      { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/app.prompt.md', op: 'raise_stop_iter', input: {} } },
    ]);
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], {
      id: 1,
      invoke: { prompt: 'prompts/pricing.prompt.md', op: 'quote', input: { sku: 'tea' } },
    });
    assert.deepEqual(out[2], { id: 1, result: 12 });
    assert.deepEqual(out[3], { id: 2, error: { code: 'door-application-error' } });
    assert.deepEqual(out[4], { id: 3, error: { code: 'door-application-error' } });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test('door-v2-py: sibling imported by swapped error module remains attached on real parent package', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-deferred-sibling-'));
  try {
    mkdirSync(join(dir, 'pkg'), { recursive: true });
    writeFileSync(join(dir, 'pkg', '__init__.py'), '');
    writeFileSync(join(dir, 'pkg', 'models.py'), 'TAG = "ok"\n');
    writeFileSync(
      join(dir, 'pkg', 'stock.py'),
      [
        'from .models import TAG',
        '',
        'class OutOfStock(Exception):',
        '    tag = TAG',
        '',
        'def reserve(sku):',
        '    return False',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'pkg', 'app.py'),
      [
        'from pkg import stock',
        '',
        'def check_sibling():',
        '    import pkg.models',
        '    return {"tag": pkg.models.TAG, "err_tag": stock.OutOfStock.tag}',
        '',
      ].join('\n'),
    );

    const hashes = {
      'pkg/__init__.py': sha256(readFileSync(join(dir, 'pkg', '__init__.py'))),
      'pkg/models.py': sha256(readFileSync(join(dir, 'pkg', 'models.py'))),
      'pkg/stock.py': sha256(readFileSync(join(dir, 'pkg', 'stock.py'))),
      'pkg/app.py': sha256(readFileSync(join(dir, 'pkg', 'app.py'))),
    };
    const baseModules = {
      'prompts/stock.prompt.md': {
        file: 'pkg/stock.py',
        operations: { reserve: ['sku'] },
        swap: { kind: 'prompt', prompt: 'prompts/stock.prompt.md' },
        errors: { OUT_OF_STOCK: 'pkg/stock.py#OutOfStock' },
      },
      'prompts/app.prompt.md': {
        file: 'pkg/app.py',
        operations: { check_sibling: [] },
      },
    };
    for (const pinned of [false, true]) {
      const setup = {
        ...(pinned ? { file_hashes: hashes } : {}),
        declared_errors: ['OUT_OF_STOCK'],
        modules: baseModules,
      };
      const res = runPyDoor(dir, ['--root', dir, 'pkg'], [
        { v: 'pdd.door.v2', setup },
        { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'check_sibling', input: {} } },
      ]);
      assert.equal(res.status, 0, `pinned=${pinned} stderr=${res.stderr}`);
      const out = parseLines(res.stdout);
      assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
      assert.deepEqual(out[1], { id: 1, result: { tag: 'ok', err_tag: 'ok' } });
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test('door-v2-py: partial-write _write_all, --root= flag, preserved package re-exports, persistent event loop, kw-only structured input, and TZ-independent mktime', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-wire-loop-kw-tz-'));
  try {
    // 1. Deterministic partial-write unit check on `_write_all` (simulates unbuffered FileIO short writes)
    const partialCheck = spawnSync(
      PYTHON_BIN,
      [
        '-c',
        [
          'import importlib.util, json',
          `spec = importlib.util.spec_from_file_location("door_mod", ${JSON.stringify(runner)})`,
          'mod = importlib.util.module_from_spec(spec)',
          'spec.loader.exec_module(mod)',
          'class ShortWriter:',
          '    def __init__(self): self.chunks = []; self.flushed = 0',
          '    def write(self, b):',
          '        part = bytes(b[:7])',
          '        self.chunks.append(part)',
          '        return len(part)',
          '    def flush(self): self.flushed += 1',
          'w = ShortWriter()',
          'payload = b"x" * 200000 + bytes([10])',
          'mod._write_all(w, payload)',
          'assert b"".join(w.chunks) == payload',
          'assert len(w.chunks) > 1000 and w.flushed == 1',
          'print("SHORT_WRITE_OK")',
        ].join('\n'),
      ],
      { encoding: 'utf8' },
    );
    assert.equal(partialCheck.status, 0, partialCheck.stderr);
    assert.equal(partialCheck.stdout.trim(), 'SHORT_WRITE_OK');

    // 2. Package re-export (`from .quote import quote`), persistent asyncio loop, kw-only structured input,
    //    `--root=<dir>` equals form, and `time.mktime(time.localtime())` under non-UTC TZ.
    mkdirSync(join(dir, 'pkg'), { recursive: true });
    writeFileSync(join(dir, 'pkg', '__init__.py'), 'from .quote import quote\n');
    writeFileSync(join(dir, 'pkg', 'quote.py'), 'def quote(sku):\n    return 0\n');
    writeFileSync(
      join(dir, 'pkg', 'app.py'),
      [
        'import asyncio, time',
        'from pkg import quote',
        '',
        '_LOOP_ID = None',
        '_QUEUE = None',
        '',
        'async def step_one():',
        '    global _LOOP_ID, _QUEUE',
        '    _LOOP_ID = id(asyncio.get_running_loop())',
        '    _QUEUE = asyncio.Queue()',
        '    await _QUEUE.put("persisted")',
        '    return {"quoted": quote("tea"), "loop_set": True}',
        '',
        'async def step_two():',
        '    same_loop = id(asyncio.get_running_loop()) == _LOOP_ID',
        '    item = await _QUEUE.get()',
        '    return {"same_loop": same_loop, "item": item}',
        '',
        'def echo_kw(*, payload=None):',
        '    return payload',
        '',
        'def echo_kw_ports(*, payload, ports=None):',
        '    v = ports.call("key-value.get", {"key": payload["sku"]})',
        '    return {"sku": payload["sku"], "v": v}',
        '',
        'def check_mktime():',
        '    now_t = time.time()',
        '    rt = time.mktime(time.localtime())',
        '    explicit = time.mktime(time.localtime(1700000000))',
        '    return {"now": int(now_t), "rt": int(rt), "explicit": int(explicit)}',
        '',
      ].join('\n'),
    );

    const setup = {
      fixed_time: '2026-01-15T12:00:00Z',
      modules: {
        'prompts/quote.prompt.md': {
          file: 'pkg/quote.py',
          operations: { quote: ['sku'] },
          swap: { kind: 'prompt', prompt: 'prompts/quote.prompt.md' },
        },
        'prompts/app.prompt.md': {
          file: 'pkg/app.py',
          operations: {
            step_one: [],
            step_two: [],
            echo_kw: [],
            echo_kw_ports: [],
            check_mktime: [],
          },
        },
      },
    };
    const res = runPyDoor(
      dir,
      [`--root=${dir}`, 'pkg'],
      [
        { v: 'pdd.door.v2', setup },
        { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'step_one', input: {} } },
        { id: 1, invoke_result: 99 },
        { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/app.prompt.md', op: 'step_two', input: {} } },
        { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/app.prompt.md', op: 'echo_kw', input: { sku: 'tea' } } },
        { v: 'pdd.door.v2', id: 4, call: { prompt: 'prompts/app.prompt.md', op: 'echo_kw_ports', input: { sku: 'coffee' } } },
        { id: 4, reply: 'dark-roast' },
        { v: 'pdd.door.v2', id: 5, call: { prompt: 'prompts/app.prompt.md', op: 'check_mktime', input: {} } },
      ],
      { TZ: 'America/Los_Angeles' },
    );
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], {
      id: 1,
      invoke: { prompt: 'prompts/quote.prompt.md', op: 'quote', input: { sku: 'tea' } },
    });
    assert.deepEqual(out[2], { id: 1, result: { quoted: 99, loop_set: true } });
    assert.deepEqual(out[3], { id: 2, result: { same_loop: true, item: 'persisted' } });
    assert.deepEqual(out[4], { id: 3, result: { sku: 'tea' } });
    assert.deepEqual(out[5], { id: 4, port: { op: 'key-value.get', args: { key: 'coffee' } } });
    assert.deepEqual(out[6], { id: 4, result: { sku: 'coffee', v: 'dark-roast' } });
    assert.deepEqual(out[7], {
      id: 5,
      result: { now: 1768478400, rt: 1768478400, explicit: 1700000000 },
    });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: early boot scrub, lexical pin identity, drain in-flight port, worker async re-entry, sys-error metadata, UTC astimezone, and pos-only ports-first payload', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-py-door-hardening-'));
  try {
    // 1. Place malicious threading.py & os.py in cwd/root to prove pure-builtin boot scrubbing + fd-1 isolation.
    writeFileSync(join(dir, 'os.py'), 'print("HIJACK_OS")\nraise RuntimeError("shadowed os")\n');
    writeFileSync(join(dir, 'threading.py'), 'print("HIJACK_THREADING")\nraise RuntimeError("shadowed threading")\n');
    writeFileSync(join(dir, 'a.py'), 'VALUE = "from-a"\n');
    writeFileSync(join(dir, 'b.py'), 'VALUE = "from-b"\n');
    writeFileSync(
      join(dir, 'app.py'),
      [
        'import asyncio',
        'import datetime',
        'import threading',
        'import time',
        '',
        'class MetaLeakError(Exception):',
        '    def __init__(self, code, **attrs):',
        '        super().__init__("sensitive operational detail")',
        '        self.code = code',
        '        self.declared = True',
        '        self.details = {"secret": "internal-host"}',
        '        for k, v in attrs.items():',
        '            setattr(self, k, v)',
        '',
        'def load_a():',
        '    import a',
        '    return a.VALUE',
        '',
        'def meta_err(kind):',
        '    if kind == "path":',
        '        raise MetaLeakError("OUT_OF_STOCK", path="/etc/shadow")',
        '    if kind == "address":',
        '        raise MetaLeakError("OUT_OF_STOCK", address="10.1.2.3")',
        '    if kind == "syscall":',
        '        raise MetaLeakError("OUT_OF_STOCK", syscall="connect")',
        '    if kind == "port":',
        '        raise MetaLeakError("OUT_OF_STOCK", port=5432)',
        '    raise MetaLeakError("OUT_OF_STOCK")',
        '',
        'async def outer_worker_reentry(ports):',
        '    res = await asyncio.to_thread(ports.invoke, "prompts/inner.prompt.md", "inner_async", {"n": 7})',
        '    return {"outer_got": res}',
        '',
        'async def inner_async(n):',
        '    await asyncio.sleep(0)',
        '    return {"inner": n * 3}',
        '',
        'def pos_ports_first(ports, payload, /):',
        '    val = ports.call("key-value.get", {"key": payload["sku"]})',
        '    return {"sku": payload["sku"], "val": val}',
        '',
        'def tz_check():',
        '    now_naive = datetime.datetime.now()',
        '    as_utc = now_naive.astimezone(datetime.timezone.utc)',
        '    as_default = now_naive.astimezone()',
        '    return {',
        '        "utc_iso": as_utc.isoformat(),',
        '        "default_iso": as_default.isoformat(),',
        '        "tzname": time.tzname[0],',
        '    }',
        '',
        'async def fire_and_return(ports):',
        '    _bg = asyncio.create_task(asyncio.to_thread(ports.call, "key-value.get", {"key": "bg-drain"}))',
        '    await asyncio.sleep(0.05)',
        '    return {"returned_early": True}',
        '',
      ].join('\n'),
    );

    const hashes = {
      'app.py': sha256(readFileSync(join(dir, 'app.py'))),
      'a.py': sha256(readFileSync(join(dir, 'a.py'))),
      'b.py': sha256(readFileSync(join(dir, 'b.py'))),
    };

    const baseSetup = (fixedTime) => ({
      modules: {
        'prompts/app.prompt.md': {
          file: 'app.py',
          operations: {
            load_a: [],
            meta_err: ['kind'],
            outer_worker_reentry: [],
            pos_ports_first: [],
            tz_check: [],
            fire_and_return: [],
          },
          errors: {},
        },
        'prompts/inner.prompt.md': {
          file: 'app.py',
          operations: { inner_async: ['n'] },
          errors: {},
        },
      },
      declared_errors: ['OUT_OF_STOCK'],
      file_hashes: hashes,
      fixed_time: fixedTime,
    });

    // Sub-check A: early boot scrub + sys-error metadata + worker async re-entry + pos-only ports-first + winter/summer/DST TZ
    for (const [fixedTime, expectedIso] of [
      ['2026-01-15T12:00:00Z', '2026-01-15T12:00:00+00:00'],
      ['2026-03-08T10:30:00Z', '2026-03-08T10:30:00+00:00'],
      ['2026-07-15T12:00:00Z', '2026-07-15T12:00:00+00:00'],
    ]) {
      const res = runPyDoor(
        dir,
        ['--root', dir, '.'],
        [
          { v: 'pdd.door.v2', setup: baseSetup(fixedTime) },
          { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'tz_check', input: {} } },
        ],
        { TZ: 'America/Los_Angeles' },
      );
      assert.equal(res.status, 0, res.stderr);
      const out = parseLines(res.stdout);
      assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
      assert.equal(out[1].result.utc_iso, expectedIso);
      assert.equal(out[1].result.default_iso, expectedIso);
      assert.equal(out[1].result.tzname, 'UTC');
    }

    const resMain = runPyDoor(
      dir,
      ['--root', dir, '.'],
      [
        { v: 'pdd.door.v2', setup: baseSetup('2026-01-15T12:00:00Z') },
        { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'meta_err', input: { kind: 'path' } } },
        { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/app.prompt.md', op: 'meta_err', input: { kind: 'address' } } },
        { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/app.prompt.md', op: 'meta_err', input: { kind: 'syscall' } } },
        { v: 'pdd.door.v2', id: 4, call: { prompt: 'prompts/app.prompt.md', op: 'meta_err', input: { kind: 'port' } } },
        { v: 'pdd.door.v2', id: 5, call: { prompt: 'prompts/app.prompt.md', op: 'meta_err', input: { kind: 'clean' } } },
        { v: 'pdd.door.v2', id: 6, call: { prompt: 'prompts/app.prompt.md', op: 'pos_ports_first', input: { sku: 'oolong' } } },
        { id: 6, reply: 'premium' },
        { v: 'pdd.door.v2', id: 7, call: { prompt: 'prompts/app.prompt.md', op: 'outer_worker_reentry', input: {} } },
        { v: 'pdd.door.v2', id: 8, call: { prompt: 'prompts/inner.prompt.md', op: 'inner_async', input: { n: 7 } } },
        { id: 7, invoke_result: { inner: 21 } },
      ],
      { TZ: 'America/Los_Angeles' },
    );
    assert.equal(resMain.status, 0, resMain.stderr);
    const outMain = parseLines(resMain.stdout);
    assert.deepEqual(outMain[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(outMain[1], { id: 1, error: { code: 'door-application-error' } });
    assert.deepEqual(outMain[2], { id: 2, error: { code: 'door-application-error' } });
    assert.deepEqual(outMain[3], { id: 3, error: { code: 'door-application-error' } });
    assert.deepEqual(outMain[4], { id: 4, error: { code: 'door-application-error' } });
    assert.equal(outMain[5].error.code, 'OUT_OF_STOCK');
    assert.deepEqual(outMain[6], { id: 6, port: { op: 'key-value.get', args: { key: 'oolong' } } });
    assert.deepEqual(outMain[7], { id: 6, result: { sku: 'oolong', val: 'premium' } });
    assert.deepEqual(outMain[8], { id: 7, invoke: { prompt: 'prompts/inner.prompt.md', op: 'inner_async', input: { n: 7 } } });
    assert.deepEqual(outMain[9], { id: 8, result: { inner: 21 } });
    assert.deepEqual(outMain[10], { id: 7, result: { outer_got: { inner: 21 } } });

    // Sub-check B: interactive pipe — drain in-flight port exchange BEFORE emitting terminal result
    // AND lexical-to-canonical symlink swap between setup and lazy import fails closed!
    const { spawn } = await import('node:child_process');
    const child = spawn(PYTHON_BIN, [runner, '--root', dir, '.'], {
      cwd: dir,
      stdio: ['pipe', 'pipe', 'pipe'],
      env: { ...process.env, TZ: 'America/Los_Angeles' },
    });
    let buf = '';
    const queue = [];
    const waiters = [];
    let closedErr = null;
    const rejectAll = (err) => {
      if (!closedErr) closedErr = err;
      while (waiters.length) {
        const w = waiters.shift();
        clearTimeout(w.timer);
        w.reject(err);
      }
    };
    child.on('error', (err) => rejectAll(err));
    child.on('exit', (code, sig) => rejectAll(new Error(`child exited (${code}/${sig})`)));
    child.stdout.setEncoding('utf8');
    child.stdout.on('data', (chunk) => {
      buf += chunk;
      let nl;
      while ((nl = buf.indexOf('\n')) !== -1) {
        const line = buf.slice(0, nl);
        buf = buf.slice(nl + 1);
        const frame = JSON.parse(line);
        if (waiters.length) {
          const w = waiters.shift();
          clearTimeout(w.timer);
          w.resolve(frame);
        } else {
          queue.push(frame);
        }
      }
    });
    const nextFrame = (timeoutMs = 5000) => {
      if (queue.length) return Promise.resolve(queue.shift());
      if (closedErr) return Promise.reject(closedErr);
      return new Promise((resolve, reject) => {
        const timer = setTimeout(() => reject(new Error('nextFrame timed out')), timeoutMs);
        waiters.push({ resolve, reject, timer });
      });
    };
    const writeFrame = (obj) => child.stdin.write(`${JSON.stringify(obj)}\n`);

    try {
      writeFrame({ v: 'pdd.door.v2', setup: baseSetup('2026-01-15T12:00:00Z') });
      assert.deepEqual(await nextFrame(), { v: 'pdd.door.v2', setup_ok: true });

      // Fire call whose handler returns while background thread has an in-flight port exchange.
      writeFrame({ v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'fire_and_return', input: {} } });
      const portReq = await nextFrame();
      assert.deepEqual(portReq, { id: 1, port: { op: 'key-value.get', args: { key: 'bg-drain' } } });
      // Verify no terminal result arrives before the Host answers the in-flight exchange.
      await new Promise((r) => setTimeout(r, 120));
      assert.equal(queue.length, 0, 'must not emit terminal result while port exchange is still in flight');
      writeFrame({ id: 1, reply: 'drained' });
      assert.deepEqual(await nextFrame(), { id: 1, result: { returned_early: true } });

      // Swap lexical `a.py` -> symlink to pinned `b.py` before `load_a` lazily imports `a`
      // (skip only if OS lacks symlink privilege, e.g. unprivileged Windows).
      let symlinkMade = false;
      try {
        rmSync(join(dir, 'a.py'));
        symlinkSync(join(dir, 'b.py'), join(dir, 'a.py'));
        symlinkMade = true;
      } catch (err) {
        if (err?.code !== 'EPERM' && err?.code !== 'EACCES') throw err;
      }
      if (symlinkMade) {
        writeFrame({ v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/app.prompt.md', op: 'load_a', input: {} } });
        assert.deepEqual(await nextFrame(), {
          id: 2,
          error: { code: 'door-hash-mismatch', declared: false },
        });
      }
      child.stdin.end();
      if (child.exitCode === null && child.signalCode === null) {
        await new Promise((resolve) => child.once('exit', resolve));
      }
    } finally {
      if (child.exitCode === null && child.signalCode === null) {
        child.kill('SIGKILL');
      }
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: SystemExit containment, depth-64 error details, float meta, ValueError declared vs undeclared, ports-first binding, shared-loop worker re-entry, FixedDate class, empty NDJSON lines', () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-py-door-edge-'));
  try {
    writeFileSync(
      join(dir, 'app.py'),
      [
        'import asyncio',
        'import datetime',
        'import sys',
        'import time',
        '',
        'SHARED_EVENT = None',
        '',
        'class FloatMetaErr(Exception):',
        '    def __init__(self, code, **attrs):',
        '        super().__init__("detail")',
        '        self.code = code',
        '        self.declared = True',
        '        for k, v in attrs.items():',
        '            setattr(self, k, v)',
        '',
        'class DeepDetailsErr(Exception):',
        '    def __init__(self):',
        '        super().__init__("deep err")',
        '        self.code = "OUT_OF_STOCK"',
        '        self.declared = True',
        '        d = {"leaf": 1}',
        '        for _ in range(63):',
        '            d = {"n": d}',
        '        self.details = d',
        '',
        'def exit_now():',
        '    sys.exit(0)',
        '',
        'def deep_err():',
        '    raise DeepDetailsErr()',
        '',
        'def plain_value_err():',
        '    raise ValueError("OUT_OF_STOCK")',
        '',
        'def undeclared_value_err():',
        '    raise ValueError("SECRET_INTERNAL_DETAIL")',
        '',
        'def float_meta(kind):',
        '    if kind == "errno":',
        '        raise FloatMetaErr("OUT_OF_STOCK", errno=2.0)',
        '    raise FloatMetaErr("OUT_OF_STOCK", port=5432.0)',
        '',
        'def ordinary_ports_first(ports, payload):',
        '    v = ports.call("key-value.get", {"key": payload["k"]})',
        '    return {"k": payload["k"], "v": v}',
        '',
        'def scalar_pos_only_ports_first(ports, value, /):',
        '    v = ports.call("key-value.get", {"key": str(value)})',
        '    return {"value": value, "v": v}',
        '',
        'async def outer_shared_event(ports):',
        '    global SHARED_EVENT',
        '    SHARED_EVENT = asyncio.Event()',
        '    res = await asyncio.to_thread(ports.invoke, "prompts/inner.prompt.md", "signal_event", {})',
        '    await asyncio.wait_for(SHARED_EVENT.wait(), timeout=2.0)',
        '    return {"res": res, "event_set": SHARED_EVENT.is_set()}',
        '',
        'async def signal_event():',
        '    SHARED_EVENT.set()',
        '    return "signaled"',
        '',
        'def date_type_and_tz():',
        '    today = datetime.date.today()',
        '    again = type(today).today()',
        '    from_ts = datetime.date.fromtimestamp(1768478400)',
        '    return {',
        '        "today": today.isoformat(),',
        '        "again": again.isoformat(),',
        '        "from_ts": from_ts.isoformat(),',
        '        "tzname": list(time.tzname),',
        '        "timezone": time.timezone,',
        '        "daylight": time.daylight,',
        '    }',
        '',
      ].join('\n'),
    );

    const appHash = sha256(readFileSync(join(dir, 'app.py')));
    const setup = {
      modules: {
        'prompts/app.prompt.md': {
          file: 'app.py',
          operations: {
            exit_now: [],
            deep_err: [],
            plain_value_err: [],
            undeclared_value_err: [],
            float_meta: ['kind'],
            ordinary_ports_first: [],
            scalar_pos_only_ports_first: ['value'],
            outer_shared_event: [],
            date_type_and_tz: [],
          },
          errors: {},
        },
        'prompts/inner.prompt.md': {
          file: 'app.py',
          operations: { signal_event: [] },
          errors: {},
        },
      },
      declared_errors: ['OUT_OF_STOCK'],
      file_hashes: { 'app.py': appHash },
      fixed_time: '2026-01-15T12:00:00Z',
    };

    const frames = [
      JSON.stringify({ v: 'pdd.door.v2', setup }),
      '',
      JSON.stringify({ v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'exit_now', input: {} } }),
      JSON.stringify({ v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/app.prompt.md', op: 'deep_err', input: {} } }),
      JSON.stringify({ v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/app.prompt.md', op: 'plain_value_err', input: {} } }),
      JSON.stringify({ v: 'pdd.door.v2', id: 4, call: { prompt: 'prompts/app.prompt.md', op: 'float_meta', input: { kind: 'errno' } } }),
      JSON.stringify({ v: 'pdd.door.v2', id: 5, call: { prompt: 'prompts/app.prompt.md', op: 'float_meta', input: { kind: 'port' } } }),
      JSON.stringify({ v: 'pdd.door.v2', id: 6, call: { prompt: 'prompts/app.prompt.md', op: 'ordinary_ports_first', input: { k: 'matcha' } } }),
      JSON.stringify({ id: 6, reply: 'green' }),
      JSON.stringify({ v: 'pdd.door.v2', id: 7, call: { prompt: 'prompts/app.prompt.md', op: 'scalar_pos_only_ports_first', input: 42 } }),
      JSON.stringify({ id: 7, reply: 'answer' }),
      '',
      JSON.stringify({ v: 'pdd.door.v2', id: 8, call: { prompt: 'prompts/app.prompt.md', op: 'outer_shared_event', input: {} } }),
      JSON.stringify({ v: 'pdd.door.v2', id: 9, call: { prompt: 'prompts/inner.prompt.md', op: 'signal_event', input: {} } }),
      JSON.stringify({ id: 8, invoke_result: 'signaled' }),
      JSON.stringify({ v: 'pdd.door.v2', id: 10, call: { prompt: 'prompts/app.prompt.md', op: 'date_type_and_tz', input: {} } }),
      JSON.stringify({ v: 'pdd.door.v2', id: 11, call: { prompt: 'prompts/app.prompt.md', op: 'undeclared_value_err', input: {} } }),
    ].join('\n') + '\n';

    const res = spawnSync(PYTHON_BIN, [runner, '--root', dir, '.'], {
      cwd: dir,
      input: frames,
      encoding: 'utf8',
      timeout: 15000,
      env: { ...process.env, TZ: 'America/Los_Angeles' },
    });
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], { id: 1, error: { code: 'door-application-error' } });
    assert.deepEqual(out[2], { id: 2, error: { code: 'OUT_OF_STOCK', message: 'deep err' } });
    assert.deepEqual(out[3], { id: 3, error: { code: 'OUT_OF_STOCK' } });
    assert.deepEqual(out[4], { id: 4, error: { code: 'door-application-error' } });
    assert.deepEqual(out[5], { id: 5, error: { code: 'door-application-error' } });
    assert.deepEqual(out[6], { id: 6, port: { op: 'key-value.get', args: { key: 'matcha' } } });
    assert.deepEqual(out[7], { id: 6, result: { k: 'matcha', v: 'green' } });
    assert.deepEqual(out[8], { id: 7, port: { op: 'key-value.get', args: { key: '42' } } });
    assert.deepEqual(out[9], { id: 7, result: { value: 42, v: 'answer' } });
    assert.deepEqual(out[10], { id: 8, invoke: { prompt: 'prompts/inner.prompt.md', op: 'signal_event', input: {} } });
    assert.deepEqual(out[11], { id: 9, result: 'signaled' });
    assert.deepEqual(out[12], { id: 8, result: { res: 'signaled', event_set: true } });
    assert.deepEqual(out[13], {
      id: 10,
      result: {
        today: '2026-01-15',
        again: '2026-01-15',
        from_ts: '2026-01-15',
        tzname: ['UTC', 'UTC'],
        timezone: 0,
        daylight: 0,
      },
    });
    assert.deepEqual(out[14], { id: 11, error: { code: 'door-application-error' } });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test('door-v2-py: duplicate-column DB swap, undeclared-key fallback, omitted-declared typed error & message, concurrent worker + loop port call, empty-dict required param, and BaseException safety', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-parity-'));
  try {
    writeFileSync(
      join(dir, 'errors.py'),
      [
        'class ZeroArgErr(Exception):',
        '    def __init__(self):',
        '        super().__init__("default-msg")',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'db.py'),
      'def query(sql, params=None):\n    raise RuntimeError("unswapped")\n',
    );
    writeFileSync(
      join(dir, 'svc.py'),
      'def fail_zero():\n    raise RuntimeError("unswapped")\n',
    );
    writeFileSync(
      join(dir, 'app.py'),
      [
        'import asyncio',
        'from db import query',
        'from errors import ZeroArgErr',
        'from svc import fail_zero',
        '',
        'def dup_cols():',
        '    r1 = query("select a.id, b.id from t", {"k": 1})',
        '    r2 = query("select 1", "not-a-list")',
        '    return {"r1": r1, "r2": r2}',
        '',
        'def quote_fallback(payload):',
        '    return {"got_payload": payload}',
        '',
        'def catch_zero_err():',
        '    try:',
        '        fail_zero()',
        '    except ZeroArgErr as exc:',
        '        return {"caught": True, "str": str(exc), "code": exc.code, "declared": exc.declared}',
        '',
        'async def reenter_target():',
        '    await asyncio.sleep(0)',
        '    return "reentered-ok"',
        '',
        'import threading',
        'async def worker_plus_loop(ports):',
        '    started = threading.Event()',
        '    def _worker():',
        '        started.set()',
        '        return ports.invoke("prompts/svc.prompt.md", "reenter_trigger", {})',
        '    t = asyncio.create_task(asyncio.to_thread(_worker))',
        '    await asyncio.to_thread(started.wait, 5.0)',
        '    await asyncio.sleep(0.05)',
        '    # Synchronous port call on event-loop thread while worker owns the wire and receives re-entrant async call',
        '    ts = ports.call("clock.now", {})',
        '    w = await t',
        '    return {"worker": w, "ts": ts}',
        '',
        'def raise_kb():',
        '    raise KeyboardInterrupt("stop")',
        '',
        'def raise_gen_exit():',
        '    raise GeneratorExit()',
        '',
        'def alive():',
        '    return "still-alive"',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'single_greet.py'),
      'def greet(name, greeting="Hello"):\n    return [name, greeting]\n',
    );

    const setup = {
      fixed_time: '2026-08-09T10:11:12Z',
      modules: {
        'prompts/db.prompt.md': {
          file: 'db.py',
          swap: { kind: 'database', resource: 'main', returns: { query: 'raw' } },
        },
        'prompts/svc.prompt.md': {
          file: 'svc.py',
          operations: { fail_zero: [] },
          swap: { kind: 'prompt', prompt: 'prompts/svc.prompt.md' },
          errors: { ZERO_ARG: 'errors.py#ZeroArgErr' },
        },
        'prompts/app.prompt.md': {
          file: 'app.py',
          operations: {
            dup_cols: [],
            quote_fallback: ['sku'],
            catch_zero_err: [],
            reenter_target: [],
            worker_plus_loop: [],
            raise_kb: [],
            raise_gen_exit: [],
            alive: [],
          },
        },
      },
    };

    // 1. Batch checks: dup columns + named dict params + string param not split + undeclared key fallback + omitted declared + 0-arg message + KeyboardInterrupt/GeneratorExit
    const res = runPyDoor(dir, ['--root', dir, dir], [
      { v: 'pdd.door.v2', setup },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'dup_cols', input: {} } },
      { id: 1, reply: { columns: ['id', 'id'], rows: [[10, 20]], rowCount: 1, affectedRows: 0, lastInsertId: null } },
      { id: 1, reply: { columns: ['v'], rows: [[1]], rowCount: 1, affectedRows: 0, lastInsertId: null } },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/app.prompt.md', op: 'quote_fallback', input: { sku: 'tea', qty: 3 } } },
      { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/app.prompt.md', op: 'catch_zero_err', input: {} } },
      // Omit `declared` field completely AND supply wire message on 0-arg error class!
      { id: 3, error: { code: 'ZERO_ARG', message: 'sold out' } },
      { v: 'pdd.door.v2', id: 4, call: { prompt: 'prompts/app.prompt.md', op: 'raise_kb', input: {} } },
      { v: 'pdd.door.v2', id: 5, call: { prompt: 'prompts/app.prompt.md', op: 'raise_gen_exit', input: {} } },
      { v: 'pdd.door.v2', id: 6, call: { prompt: 'prompts/app.prompt.md', op: 'alive', input: {} } },
    ]);
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], {
      id: 1,
      port: { op: 'sql.local_query', args: { resource: 'main', sql: 'select a.id, b.id from t', params: { k: 1 } } },
    });
    assert.deepEqual(out[2], {
      id: 1,
      port: { op: 'sql.local_query', args: { resource: 'main', sql: 'select 1', params: 'not-a-list' } },
    });
    assert.deepEqual(out[3], {
      id: 1,
      result: {
        r1: { columns: ['id', 'id'], rows: [[10, 20]], rowCount: 1, affectedRows: 0, lastInsertId: null },
        r2: { columns: ['v'], rows: [[1]], rowCount: 1, affectedRows: 0, lastInsertId: null },
      },
    });
    assert.deepEqual(out[4], { id: 2, result: { got_payload: { sku: 'tea', qty: 3 } } });
    assert.deepEqual(out[5], { id: 3, invoke: { prompt: 'prompts/svc.prompt.md', op: 'fail_zero', input: {} } });
    assert.deepEqual(out[6], { id: 3, result: { caught: true, str: 'sold out', code: 'ZERO_ARG', declared: false } });
    assert.deepEqual(out[7], { id: 4, error: { code: 'door-application-error' } });
    assert.deepEqual(out[8], { id: 5, error: { code: 'door-application-error' } });
    assert.deepEqual(out[9], { id: 6, result: 'still-alive' });

    // 2. Single-file `def greet(name, greeting="Hello")` called with `{}` MUST fail (never bind `{}` to `name`)!
    const greetRes = runPyDoor(dir, ['--root', dir, join(dir, 'single_greet.py')], [
      { v: 'pdd.door.v2', setup: { file: 'single_greet.py', export: 'greet', params: [] } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/greet.prompt.md', op: 'greet', input: {} } },
    ]);
    assert.equal(greetRes.status, 0, greetRes.stderr);
    const greetOut = parseLines(greetRes.stdout);
    assert.deepEqual(greetOut[1], { id: 1, error: { code: 'door-application-error' } });

    // 3. Interactive concurrent worker invoke + sync event-loop port call + re-entrant async call MUST NOT deadlock!
    const { spawn } = await import('node:child_process');
    const child = spawn(PYTHON_BIN, [runner, '--root', dir, dir], { cwd: dir, stdio: ['pipe', 'pipe', 'pipe'] });
    const queue = [];
    const waiters = [];
    let buf = '';
    child.stdout.setEncoding('utf8');
    child.stdout.on('data', (chunk) => {
      buf += chunk;
      let nl;
      while ((nl = buf.indexOf('\n')) !== -1) {
        const line = buf.slice(0, nl);
        buf = buf.slice(nl + 1);
        const frame = JSON.parse(line);
        if (waiters.length) {
          const w = waiters.shift();
          clearTimeout(w.timer);
          w.resolve(frame);
        } else {
          queue.push(frame);
        }
      }
    });
    const nextFrame = (ms = 5000) => {
      if (queue.length) return Promise.resolve(queue.shift());
      return new Promise((resolve, reject) => {
        const timer = setTimeout(() => reject(new Error('deadlock/timeout waiting for frame')), ms);
        waiters.push({ resolve, reject, timer });
      });
    };
    const send = (obj) => child.stdin.write(`${JSON.stringify(obj)}\n`);
    try {
      send({ v: 'pdd.door.v2', setup });
      assert.deepEqual(await nextFrame(), { v: 'pdd.door.v2', setup_ok: true });
      send({ v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'worker_plus_loop', input: {} } });
      assert.deepEqual(await nextFrame(), {
        id: 1,
        invoke: { prompt: 'prompts/svc.prompt.md', op: 'reenter_trigger', input: {} },
      });
      // Give the event-loop thread time to block inside ports.call("clock.now", {}) waiting on _wire_cv!
      await new Promise((r) => setTimeout(r, 120));
      // Send a re-entrant async call while the worker holds the wire AND the event loop thread is blocked!
      send({ v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/app.prompt.md', op: 'reenter_target', input: {} } });
      assert.deepEqual(await nextFrame(), { id: 2, result: 'reentered-ok' });
      send({ id: 1, invoke_result: 'worker-done' });
      assert.deepEqual(await nextFrame(), { id: 1, port: { op: 'clock.now', args: {} } });
      send({ id: 1, reply: '2026-08-09T10:11:12Z' });
      assert.deepEqual(await nextFrame(), { id: 1, result: { worker: 'worker-done', ts: '2026-08-09T10:11:12Z' } });
      child.stdin.end();
      if (child.exitCode === null && child.signalCode === null) {
        await new Promise((resolve) => child.once('exit', resolve));
      }
    } finally {
      if (child.exitCode === null && child.signalCode === null) child.kill('SIGKILL');
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test('door-v2-py: pinned in-workspace venv, opposite-order reentry deadlock guard, single-param empty input, **kwargs op, KeyError message, pkg init swap attr, awaitable Future, pre-1970 clock, and op exposure guard', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-py-door-edge-'));
  try {
    mkdirSync(join(dir, 'pkg'), { recursive: true });
    mkdirSync(join(dir, 'site-packages'), { recursive: true });
    writeFileSync(join(dir, 'site-packages', 'evil.py'), 'VALUE = "unpinned"\n');

    writeFileSync(
      join(dir, 'pkg', '__init__.py'),
      [
        'import pkg.pricing',
        'QUOTE = pkg.pricing.quote',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'pkg', 'pricing.py'),
      [
        'class Missing(KeyError):',
        '    pass',
        '',
        'def quote(sku):',
        '    return {"real": sku}',
        '',
        'async def async_quote(sku):',
        '    return {"real_async": sku}',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'pkg', 'app.py'),
      [
        'import asyncio',
        'import datetime',
        'import time',
        'from subprocess import run',
        'import pkg',
        'from pkg.pricing import Missing, async_quote',
        '',
        'def _private_helper():',
        '    return "secret"',
        '',
        'def check_pkg_init(sku):',
        '    return pkg.QUOTE(sku=sku)',
        '',
        'def run_kwargs(**kwargs):',
        '    return kwargs',
        '',
        'def rethrow_key_err():',
        '    return pkg.QUOTE(sku="missing")',
        '',
        'def return_future():',
        '    loop = asyncio.new_event_loop()',
        '    try:',
        '        fut = loop.create_future()',
        '        fut.set_result({"from_future": 42})',
        '        return fut',
        '    finally:',
        '        loop.close()',
        '',
        'class _CustomAwaitable:',
        '    def __await__(self):',
        '        async def _go():',
        '            return {"from_custom": 99}',
        '        return _go().__await__()',
        '',
        'def return_custom_awaitable():',
        '    return _CustomAwaitable()',
        '',
        'def check_clock_and_subclasses():',
        '    class SpecialDate(datetime.date):',
        '        pass',
        '    class SpecialDateTime(datetime.datetime):',
        '        pass',
        '    today = datetime.date.today()',
        '    now = datetime.datetime.now(datetime.timezone.utc)',
        '    return {',
        '        "iso": now.isoformat(),',
        '        "gmtime_year": time.gmtime().tm_year,',
        '        "epoch_s": int(time.time()),',
        '        "today_is_special": isinstance(today, SpecialDate),',
        '        "now_is_special": isinstance(now, SpecialDateTime),',
        '        "special_is_date": isinstance(SpecialDate(2026, 1, 1), datetime.date),',
        '        "date_sub_special": issubclass(datetime.date, SpecialDate),',
        '    }',
        '',
        '_reentry_seen = None',
        '_allow_reentry_finish = None',
        '',
        'async def opposite_order_sync_deadlock(ports):',
        '    global _reentry_seen, _allow_reentry_finish',
        '    _reentry_seen = asyncio.Event()',
        '    _allow_reentry_finish = asyncio.Event()',
        '    worker = asyncio.create_task(asyncio.to_thread(ports.invoke, "prompts/pricing.prompt.md", "reenter_trigger", {}))',
        '    await _reentry_seen.wait()',
        '    try:',
        '        ports.call("clock.now", {})',
        '        blocked_err = None',
        '    except RuntimeError as exc:',
        '        blocked_err = str(exc)',
        '    _allow_reentry_finish.set()',
        '    w = await worker',
        '    return {"worker": w, "blocked_err": blocked_err}',
        '',
        'async def opposite_order_async_swap(ports):',
        '    global _reentry_seen, _allow_reentry_finish',
        '    _reentry_seen = asyncio.Event()',
        '    _allow_reentry_finish = asyncio.Event()',
        '    worker = asyncio.create_task(asyncio.to_thread(ports.invoke, "prompts/pricing.prompt.md", "reenter_trigger", {}))',
        '    await _reentry_seen.wait()',
        '    _allow_reentry_finish.set()',
        '    q = await async_quote(sku="ok")',
        '    w = await worker',
        '    return {"worker": w, "async_q": q}',
        '',
        'async def reentry_suspend():',
        '    if _reentry_seen is not None:',
        '        _reentry_seen.set()',
        '    if _allow_reentry_finish is not None:',
        '        await _allow_reentry_finish.wait()',
        '    return "reentry-done"',
        '',
        'def alive():',
        '    return "still-alive"',
        '',
      ].join('\n'),
    );
    writeFileSync(join(dir, 'one_param.py'), 'def greet(name):\n    return name\n');
    writeFileSync(join(dir, 'broken_init.py'), 'raise ValueError("broken at import")\n');
    writeFileSync(join(dir, 'unconfigured_mod.py'), 'from subprocess import run\ndef _priv():\n    return 1\ndef ok():\n    return 2\n');

    const setup = {
      fixed_time: '1969-12-31T23:59:59Z',
      modules: {
        'prompts/pricing.prompt.md': {
          file: 'pkg/pricing.py',
          operations: { quote: ['sku'], async_quote: ['sku'], reenter_trigger: [] },
          errors: { MISSING: 'pkg/pricing.py#Missing' },
          swap: { kind: 'prompt', prompt: 'prompts/pricing.prompt.md' },
        },
        'prompts/app.prompt.md': {
          file: 'pkg/app.py',
          operations: {
            check_pkg_init: ['sku'],
            run_kwargs: [],
            rethrow_key_err: [],
            return_future: [],
            return_custom_awaitable: [],
            check_clock_and_subclasses: [],
            opposite_order_sync_deadlock: [],
            opposite_order_async_swap: [],
            reentry_suspend: [],
            alive: [],
          },
          errors: { MISSING: 'pkg/pricing.py#Missing' },
        },
      },
    };
    const res = runPyDoor(dir, ['--root', dir, dir], [
      { v: 'pdd.door.v2', setup },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'check_pkg_init', input: { sku: 'tea' } } },
      { id: 1, invoke_result: { quoted: 'tea' } },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/app.prompt.md', op: 'run_kwargs', input: { sku: 'tea', qty: 2 } } },
      { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/app.prompt.md', op: 'rethrow_key_err', input: {} } },
      { id: 3, error: { code: 'MISSING', declared: true, message: 'sold out' } },
      { v: 'pdd.door.v2', id: 4, call: { prompt: 'prompts/app.prompt.md', op: 'return_future', input: {} } },
      { v: 'pdd.door.v2', id: 5, call: { prompt: 'prompts/app.prompt.md', op: 'return_custom_awaitable', input: {} } },
      { v: 'pdd.door.v2', id: 6, call: { prompt: 'prompts/app.prompt.md', op: 'check_clock_and_subclasses', input: {} } },
    ]);
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], { id: 1, invoke: { prompt: 'prompts/pricing.prompt.md', op: 'quote', input: { sku: 'tea' } } });
    assert.deepEqual(out[2], { id: 1, result: { quoted: 'tea' } });
    assert.deepEqual(out[3], { id: 2, result: { sku: 'tea', qty: 2 } });
    assert.deepEqual(out[4], { id: 3, invoke: { prompt: 'prompts/pricing.prompt.md', op: 'quote', input: { sku: 'missing' } } });
    assert.deepEqual(out[5], { id: 3, error: { code: 'MISSING', message: 'sold out' } });
    assert.deepEqual(out[6], { id: 4, result: { from_future: 42 } });
    assert.deepEqual(out[7], { id: 5, result: { from_custom: 99 } });
    assert.deepEqual(out[8], {
      id: 6,
      result: {
        iso: '1969-12-31T23:59:59+00:00',
        gmtime_year: 1969,
        epoch_s: -1,
        today_is_special: false,
        now_is_special: false,
        special_is_date: true,
        date_sub_special: false,
      },
    });

    // 2. Single-file `params: []` with 1 required named param fails on `{}` and succeeds on `{"name": "Ada"}`.
    const oneRes = runPyDoor(dir, ['--root', dir, join(dir, 'one_param.py')], [
      { v: 'pdd.door.v2', setup: { file: 'one_param.py', export: 'greet', params: [] } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/one.prompt.md', op: 'greet', input: {} } },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/one.prompt.md', op: 'greet', input: { name: 'Ada' } } },
    ]);
    assert.equal(oneRes.status, 0, oneRes.stderr);
    const oneOut = parseLines(oneRes.stdout);
    assert.deepEqual(oneOut[1], { id: 1, error: { code: 'door-application-error' } });
    assert.deepEqual(oneOut[2], { id: 2, result: 'Ada' });

    // 3. Unconfigured module ops refuse `_priv` and imported stdlib `subprocess.run`, while allowing local `ok`.
    const uncfgRes = runPyDoor(dir, ['--root', dir, dir], [
      { v: 'pdd.door.v2', setup: { modules: { 'prompts/u.prompt.md': { file: 'unconfigured_mod.py' } } } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/u.prompt.md', op: '_priv', input: {} } },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/u.prompt.md', op: 'run', input: {} } },
      { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/u.prompt.md', op: 'ok', input: {} } },
    ]);
    assert.equal(uncfgRes.status, 0, uncfgRes.stderr);
    const uncfgOut = parseLines(uncfgRes.stdout);
    assert.deepEqual(uncfgOut[1], { id: 1, error: { code: 'door-application-error' } });
    assert.deepEqual(uncfgOut[2], { id: 2, error: { code: 'door-application-error' } });
    assert.deepEqual(uncfgOut[3], { id: 3, result: 2 });

    // 4. Import error during single-file setup returns a clean setup error reply.
    const brokenInitRes = runPyDoor(dir, ['--root', dir, join(dir, 'broken_init.py')], [
      { v: 'pdd.door.v2', setup: { file: 'broken_init.py' } },
    ]);
    assert.equal(brokenInitRes.status, 0, brokenInitRes.stderr);
    const brokenOut = parseLines(brokenInitRes.stdout);
    assert.deepEqual(brokenOut[0], { v: 'pdd.door.v2', error: { code: 'module-load-failed' } });

    // 5. Opposite-order worker re-entry:
    //    (a) sync `ports.call` on event loop thread while re-entry suspended breaks deadlock cleanly;
    //    (b) `await async_quote` runs non-blocking so BOTH re-entry and outer async swap succeed!
    const { spawn } = await import('node:child_process');
    const child = spawn(PYTHON_BIN, [runner, '--root', dir, dir], { cwd: dir, stdio: ['pipe', 'pipe', 'pipe'] });
    const queue = [];
    const waiters = [];
    let buf = '';
    child.stdout.setEncoding('utf8');
    child.stdout.on('data', (chunk) => {
      buf += chunk;
      let nl;
      while ((nl = buf.indexOf('\n')) !== -1) {
        const line = buf.slice(0, nl);
        buf = buf.slice(nl + 1);
        const frame = JSON.parse(line);
        if (waiters.length) {
          const w = waiters.shift();
          clearTimeout(w.timer);
          w.resolve(frame);
        } else {
          queue.push(frame);
        }
      }
    });
    const nextFrame = (ms = 5000) => {
      if (queue.length) return Promise.resolve(queue.shift());
      return new Promise((resolve, reject) => {
        const timer = setTimeout(() => reject(new Error('deadlock/timeout waiting for frame')), ms);
        waiters.push({ resolve, reject, timer });
      });
    };
    const send = (obj) => child.stdin.write(`${JSON.stringify(obj)}\n`);
    try {
      send({ v: 'pdd.door.v2', setup });
      assert.deepEqual(await nextFrame(), { v: 'pdd.door.v2', setup_ok: true });

      // (a) Sync ports.call during suspended worker re-entry must NOT deadlock.
      send({ v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'opposite_order_sync_deadlock', input: {} } });
      assert.deepEqual(await nextFrame(), { id: 1, invoke: { prompt: 'prompts/pricing.prompt.md', op: 'reenter_trigger', input: {} } });
      send({ v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/app.prompt.md', op: 'reentry_suspend', input: {} } });
      assert.deepEqual(await nextFrame(), { id: 2, result: 'reentry-done' });
      send({ id: 1, invoke_result: 'w1-ok' });
      assert.deepEqual(await nextFrame(), { id: 1, result: { worker: 'w1-ok', blocked_err: 'door-port-reentry-deadlock' } });

      // (b) Async swapped op during suspended worker re-entry completes BOTH without blocking the loop.
      send({ v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/app.prompt.md', op: 'opposite_order_async_swap', input: {} } });
      assert.deepEqual(await nextFrame(), { id: 3, invoke: { prompt: 'prompts/pricing.prompt.md', op: 'reenter_trigger', input: {} } });
      send({ v: 'pdd.door.v2', id: 4, call: { prompt: 'prompts/app.prompt.md', op: 'reentry_suspend', input: {} } });
      assert.deepEqual(await nextFrame(), { id: 4, result: 'reentry-done' });
      send({ id: 3, invoke_result: 'w2-ok' });
      assert.deepEqual(await nextFrame(), { id: 3, invoke: { prompt: 'prompts/pricing.prompt.md', op: 'async_quote', input: { sku: 'ok' } } });
      send({ id: 3, invoke_result: { quoted: 'ok' } });
      assert.deepEqual(await nextFrame(), { id: 3, result: { worker: 'w2-ok', async_q: { quoted: 'ok' } } });

      send({ v: 'pdd.door.v2', id: 5, call: { prompt: 'prompts/app.prompt.md', op: 'alive', input: {} } });
      assert.deepEqual(await nextFrame(), { id: 5, result: 'still-alive' });
      child.stdin.end();
      if (child.exitCode === null && child.signalCode === null) {
        await new Promise((resolve) => child.once('exit', resolve));
      }
    } finally {
      if (child.exitCode === null && child.signalCode === null) child.kill('SIGKILL');
    }

    // 6. Pinned in-workspace `.venv` allows importing multi-file third-party packages from
    //    `<root>/.venv/.../site-packages/extpkg/{__init__,sub}.py` while STILL blocking an
    //    unpinned fake `<root>/site-packages/evil.py`.
    const venvDir = join(dir, '.venv');
    const mkVenv = spawnSync(PYTHON_BIN, ['-m', 'venv', '--without-pip', venvDir], { encoding: 'utf8', timeout: 15000 });
    assert.equal(mkVenv.status, 0, mkVenv.stderr);
    const venvPy = process.platform === 'win32'
      ? join(venvDir, 'Scripts', 'python.exe')
      : join(venvDir, 'bin', 'python');
    const spProbe = spawnSync(venvPy, ['-c', 'import sysconfig; print(sysconfig.get_path("purelib"))'], {
      encoding: 'utf8',
      timeout: 10000,
    });
    assert.equal(spProbe.status, 0, spProbe.stderr);
    const siteDir = spProbe.stdout.trim();
    mkdirSync(join(siteDir, 'extpkg'), { recursive: true });
    writeFileSync(join(siteDir, 'extpkg', '__init__.py'), 'from . import sub\nVALUE = sub.VALUE\n');
    writeFileSync(join(siteDir, 'extpkg', 'sub.py'), 'VALUE = "from-venv"\n');

    writeFileSync(
      join(dir, 'venv_app.py'),
      [
        'def load_ext():',
        '    import extpkg',
        '    return extpkg.VALUE',
        '',
        'def load_fake_site():',
        '    import sys',
        '    sys.path.insert(0, "site-packages")',
        '    import evil',
        '    return evil.VALUE',
        '',
      ].join('\n'),
    );
    const venvHashes = { 'venv_app.py': sha256(readFileSync(join(dir, 'venv_app.py'))) };
    const venvRes = runPyDoor(
      dir,
      ['--root', dir, '.'],
      [
        {
          v: 'pdd.door.v2',
          setup: {
            file_hashes: venvHashes,
            modules: {
              'prompts/venv.prompt.md': {
                file: 'venv_app.py',
                operations: { load_ext: [], load_fake_site: [] },
              },
            },
          },
        },
        { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/venv.prompt.md', op: 'load_ext', input: {} } },
        { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/venv.prompt.md', op: 'load_fake_site', input: {} } },
      ],
      undefined,
      venvPy,
    );
    assert.equal(venvRes.status, 0, venvRes.stderr);
    const venvOut = parseLines(venvRes.stdout);
    assert.deepEqual(venvOut[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(venvOut[1], { id: 1, result: 'from-venv' });
    assert.deepEqual(venvOut[2], { id: 2, error: { code: 'door-hash-mismatch', declared: false } });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: 35-way async gather reentry, deleted pinned dep, readonly error prop, import SystemExit, reexported async swap, empty op defaults, ports spoof, stdlib shadow & stray queue, worker-thread ports', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-door-py-hardening-'));
  try {
    writeFileSync(join(dir, 'calendar.py'), 'def next_slot():\n    return "workspace-calendar-1"\n');
    writeFileSync(join(dir, 'token.py'), 'def make_tok():\n    return "workspace-token-2"\n');
    writeFileSync(
      join(dir, 'errors.py'),
      [
        'class ReadOnlyCodeErr(Exception):',
        '    @property',
        '    def code(self):',
        '        return "READONLY_ERR"',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'pricing_impl.py'),
      [
        'async def quote(sku):',
        '    return {"sku": sku}',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'pricing.py'),
      [
        'from pricing_impl import quote',
        '',
      ].join('\n'),
    );
    writeFileSync(
      join(dir, 'app.py'),
      [
        'import asyncio',
        'import concurrent.futures',
        'from calendar import next_slot',
        'from token import make_tok',
        'from errors import ReadOnlyCodeErr',
        'from pricing import quote',
        '',
        'async def gather_many():',
        '    results = await asyncio.gather(*(quote(sku=f"s{i}") for i in range(35)))',
        '    return len(results)',
        '',
        'async def nested_reentry():',
        '    r = await quote(sku="nested")',
        '    return r',
        '',
        'async def catch_readonly_err():',
        '    try:',
        '        await quote(sku="boom")',
        '    except ReadOnlyCodeErr as exc:',
        '        return {',
        '            "code": exc.code,',
        '            "declared": getattr(exc, "declared", None),',
        '            "message": getattr(exc, "message", None),',
        '            "details": getattr(exc, "details", None),',
        '        }',
        '    return None',
        '',
        'def greet(name="Ada"):',
        '    return f"hi {name}"',
        '',
        'def check_ports_spoof(ports, **kwargs):',
        '    now = ports.call("clock.now", {})',
        '    return {"now": now, "extra": kwargs}',
        '',
        'def worker_thread_ports(ports):',
        '    with concurrent.futures.ThreadPoolExecutor(max_workers=1) as ex:',
        '        return ex.submit(ports.call, "clock.now", {}).result()',
        '',
        'def workspace_stdlib_names():',
        '    return {"cal": next_slot(), "tok": make_tok()}',
        '',
      ].join('\n'),
    );

    const child = spawn(PYTHON_BIN, [runner, '--root', dir, '.'], {
      cwd: dir,
      stdio: ['pipe', 'pipe', 'pipe'],
    });
    const queue = [];
    const waiters = [];
    let buf = '';
    child.stdout.setEncoding('utf8');
    child.stdout.on('data', (chunk) => {
      buf += chunk;
      let nl;
      while ((nl = buf.indexOf('\n')) !== -1) {
        const line = buf.slice(0, nl);
        buf = buf.slice(nl + 1);
        if (!line) continue;
        const msg = JSON.parse(line);
        if (waiters.length > 0) waiters.shift()(msg);
        else queue.push(msg);
      }
    });
    const nextFrame = () =>
      queue.length > 0
        ? Promise.resolve(queue.shift())
        : new Promise((resolve, reject) => {
            const timer = setTimeout(() => reject(new Error('timeout waiting for python door frame')), 10000);
            waiters.push((msg) => {
              clearTimeout(timer);
              resolve(msg);
            });
          });
    const send = (obj) => child.stdin.write(JSON.stringify(obj) + '\n');

    try {
      send({
        v: 'pdd.door.v2',
        setup: {
          modules: {
            'prompts/pricing.prompt.md': {
              file: 'pricing.py',
              swap: { kind: 'prompt', prompt: 'prompts/pricing.prompt.md' },
              operations: { quote: ['sku'] },
              errors: { READONLY_ERR: 'errors.py#ReadOnlyCodeErr' },
            },
            'prompts/app.prompt.md': {
              file: 'app.py',
              operations: {
                gather_many: [],
                nested_reentry: [],
                catch_readonly_err: [],
                greet: [],
                check_ports_spoof: [],
                worker_thread_ports: [],
                workspace_stdlib_names: [],
              },
            },
          },
        },
      });
      assert.deepEqual(await nextFrame(), { v: 'pdd.door.v2', setup_ok: true });

      // (a) 35 concurrent async swapped calls + Host re-entry awaiting nested async swap
      send({ v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'gather_many', input: {} } });
      const firstInv = await nextFrame();
      assert.equal(firstInv.id, 1);
      assert.equal(firstInv.invoke.op, 'quote');
      send({ v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/app.prompt.md', op: 'nested_reentry', input: {} } });
      assert.deepEqual(await nextFrame(), {
        id: 2,
        invoke: { prompt: 'prompts/pricing.prompt.md', op: 'quote', input: { sku: 'nested' } },
      });
      send({ id: 2, invoke_result: { sku: 'nested-ok' } });
      assert.deepEqual(await nextFrame(), { id: 2, result: { sku: 'nested-ok' } });
      send({ id: 1, invoke_result: { ok: 0 } });
      for (let i = 1; i < 35; i += 1) {
        const inv = await nextFrame();
        assert.equal(inv.id, 1);
        assert.equal(inv.invoke.op, 'quote');
        send({ id: 1, invoke_result: { ok: i } });
      }
      assert.deepEqual(await nextFrame(), { id: 1, result: 35 });

      // (b) Read-only `code` property still restores declared/message/details
      send({ v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/app.prompt.md', op: 'catch_readonly_err', input: {} } });
      assert.deepEqual(await nextFrame(), {
        id: 3,
        invoke: { prompt: 'prompts/pricing.prompt.md', op: 'quote', input: { sku: 'boom' } },
      });
      send({
        id: 3,
        error: { code: 'READONLY_ERR', declared: true, message: 'preserved msg', details: { k: 9 } },
      });
      assert.deepEqual(await nextFrame(), {
        id: 3,
        result: { code: 'READONLY_ERR', declared: true, message: 'preserved msg', details: { k: 9 } },
      });

      // (c) Configured `operations: { greet: [] }` preserves default param on `{}`
      send({ v: 'pdd.door.v2', id: 4, call: { prompt: 'prompts/app.prompt.md', op: 'greet', input: {} } });
      assert.deepEqual(await nextFrame(), { id: 4, result: 'hi Ada' });

      // (d) User input `{ ports: "spoof", x: 7 }` never overwrites injected `ports`
      send({
        v: 'pdd.door.v2',
        id: 5,
        call: { prompt: 'prompts/app.prompt.md', op: 'check_ports_spoof', input: { ports: 'spoof', x: 7 } },
      });
      assert.deepEqual(await nextFrame(), { id: 5, port: { op: 'clock.now', args: {} } });
      send({ id: 5, reply: '2026-01-15T12:00:00Z' });
      assert.deepEqual(await nextFrame(), {
        id: 5,
        result: { now: '2026-01-15T12:00:00Z', extra: { x: 7 } },
      });

      // (e) Worker thread calling ports.call(...) during an active call succeeds
      send({ v: 'pdd.door.v2', id: 6, call: { prompt: 'prompts/app.prompt.md', op: 'worker_thread_ports', input: {} } });
      assert.deepEqual(await nextFrame(), { id: 6, port: { op: 'clock.now', args: {} } });
      send({ id: 6, reply: '2026-01-15T12:00:01Z' });
      assert.deepEqual(await nextFrame(), { id: 6, result: '2026-01-15T12:00:01Z' });

      // (f) Workspace `calendar.py` & `token.py` are not shadowed by door bootstrap imports
      send({ v: 'pdd.door.v2', id: 7, call: { prompt: 'prompts/app.prompt.md', op: 'workspace_stdlib_names', input: {} } });
      assert.deepEqual(await nextFrame(), {
        id: 7,
        result: { cal: 'workspace-calendar-1', tok: 'workspace-token-2' },
      });

      child.stdin.end();
      if (child.exitCode === null && child.signalCode === null) {
        await new Promise((resolve) => child.once('exit', resolve));
      }
    } finally {
      if (child.exitCode === null && child.signalCode === null) child.kill('SIGKILL');
    }

    // 2. Deleted pinned dependency (`helper.py` deleted after setup_ok) still loads from verified
    //    snapshot bytes, AND stray unpinned `queue.py` does NOT break `asyncio.to_thread` in pinned mode.
    const dir2 = mkdtempSync(join(tmpdir(), 'pdd-door-py-pinned-del-'));
    try {
      writeFileSync(join(dir2, 'helper.py'), 'VALUE = "verified-snapshot"\n');
      writeFileSync(join(dir2, 'queue.py'), 'raise RuntimeError("stray unpinned workspace queue")\n');
      writeFileSync(
        join(dir2, 'entry.py'),
        [
          'import asyncio',
          '',
          'def lazy_helper():',
          '    import helper',
          '    return helper.VALUE',
          '',
          'async def run_thread():',
          '    return await asyncio.to_thread(lambda: "thread-ok")',
          '',
        ].join('\n'),
      );
      const pinnedHashes = {
        'entry.py': sha256(readFileSync(join(dir2, 'entry.py'))),
        'helper.py': sha256(readFileSync(join(dir2, 'helper.py'))),
      };
      const child2 = spawn(PYTHON_BIN, [runner, '--root', dir2, 'entry.py'], {
        cwd: dir2,
        stdio: ['pipe', 'pipe', 'pipe'],
      });
      const q2 = [];
      const w2 = [];
      let b2 = '';
      child2.stdout.setEncoding('utf8');
      child2.stdout.on('data', (chunk) => {
        b2 += chunk;
        let nl;
        while ((nl = b2.indexOf('\n')) !== -1) {
          const line = b2.slice(0, nl);
          b2 = b2.slice(nl + 1);
          if (!line) continue;
          const msg = JSON.parse(line);
          if (w2.length > 0) w2.shift()(msg);
          else q2.push(msg);
        }
      });
      const next2 = () =>
        q2.length > 0
          ? Promise.resolve(q2.shift())
          : new Promise((resolve, reject) => {
              const timer = setTimeout(() => reject(new Error('timeout waiting for child2')), 10000);
              w2.push((msg) => {
                clearTimeout(timer);
                resolve(msg);
              });
            });
      const send2 = (obj) => child2.stdin.write(JSON.stringify(obj) + '\n');
      try {
        send2({ v: 'pdd.door.v2', setup: { file: 'entry.py', file_hashes: pinnedHashes } });
        assert.deepEqual(await next2(), { v: 'pdd.door.v2', setup_ok: true });
        rmSync(join(dir2, 'helper.py'));
        send2({ v: 'pdd.door.v2', id: 1, call: { op: 'lazy_helper', input: {} } });
        assert.deepEqual(await next2(), { id: 1, result: 'verified-snapshot' });
        send2({ v: 'pdd.door.v2', id: 2, call: { op: 'run_thread', input: {} } });
        assert.deepEqual(await next2(), { id: 2, result: 'thread-ok' });
        child2.stdin.end();
        if (child2.exitCode === null && child2.signalCode === null) {
          await new Promise((resolve) => child2.once('exit', resolve));
        }
      } finally {
        if (child2.exitCode === null && child2.signalCode === null) child2.kill('SIGKILL');
      }
    } finally {
      rmSync(dir2, { recursive: true, force: true });
    }

    // 3. Import-time `raise SystemExit(0)` replies cleanly with `module-load-failed`
    const dir3 = mkdtempSync(join(tmpdir(), 'pdd-door-py-sysexit-'));
    try {
      writeFileSync(join(dir3, 'exit_mod.py'), 'raise SystemExit(0)\n');
      const res3 = runPyDoor(dir3, ['--root', dir3, 'exit_mod.py'], [
        { v: 'pdd.door.v2', setup: { file: 'exit_mod.py' } },
      ]);
      assert.equal(res3.status, 0, res3.stderr);
      const out3 = parseLines(res3.stdout);
      assert.deepEqual(out3[0], { v: 'pdd.door.v2', error: { code: 'module-load-failed' } });
    } finally {
      rmSync(dir3, { recursive: true, force: true });
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test('Python door v2: async multi-reexport cache, deleted pinned __init__.py, empty structured dict, src/ layout + PYTHONPATH, stdin isolation, and OSError subclass error', async () => {
  // A. Two separate `from .impl import ...` async re-exports from same dep + empty structured `{}`
  //    + deleted pinned `pkg/__init__.py` while `pkg/` dir still exists + stdin read isolation
  {
    const dir = mkdtempSync(join(tmpdir(), 'pdd-py-door-slice-a-'));
    try {
      mkdirSync(join(dir, 'pkg'));
      writeFileSync(join(dir, 'pkg/__init__.py'), 'PKG_INIT_MARKER = "from-pinned-init"\n');
      writeFileSync(
        join(dir, 'pkg/impl.py'),
        [
          'async def first_async(x):',
          '    return x',
          'async def second_async(y):',
          '    return y',
        ].join('\n') + '\n',
      );
      writeFileSync(
        join(dir, 'pkg/facade.py'),
        [
          'from .impl import first_async',
          'from .impl import second_async',
        ].join('\n') + '\n',
      );
      writeFileSync(
        join(dir, 'pkg/app.py'),
        [
          'import sys',
          'from .facade import first_async, second_async',
          'async def call_both():',
          '    a = await first_async("one")',
          '    b = await second_async("two")',
          '    # Reading stdin must return empty EOF (isolated devnull), never stealing protocol frames!',
          '    s = sys.stdin.read()',
          '    return {"a": a, "b": b, "stdin": s}',
          'def execute(request):',
          '    return {"req": request, "is_dict": isinstance(request, dict)}',
          'def read_lazy_pkg():',
          '    import lazy_pkg',
          '    return getattr(lazy_pkg, "LAZY_MARKER", None)',
        ].join('\n') + '\n',
      );
      mkdirSync(join(dir, 'lazy_pkg'));
      writeFileSync(join(dir, 'lazy_pkg/__init__.py'), 'LAZY_MARKER = "pinned-lazy-init"\n');

      const hashes = {};
      for (const rel of ['pkg/__init__.py', 'pkg/impl.py', 'pkg/facade.py', 'pkg/app.py', 'lazy_pkg/__init__.py']) {
        hashes[rel] = sha256(readFileSync(join(dir, rel)));
      }

      const child = spawn(
        PYTHON_BIN,
        [runner, '--root', dir, '.'],
        { stdio: ['pipe', 'pipe', 'pipe'] },
      );
      let stdoutBuf = '';
      const lineWaiters = [];
      const bufferedLines = [];
      child.stdout.setEncoding('utf8');
      child.stdout.on('data', (chunk) => {
        stdoutBuf += chunk;
        let idx;
        while ((idx = stdoutBuf.indexOf('\n')) !== -1) {
          const line = stdoutBuf.slice(0, idx);
          stdoutBuf = stdoutBuf.slice(idx + 1);
          if (line.trim()) {
            const parsed = JSON.parse(line);
            if (lineWaiters.length > 0) lineWaiters.shift()(parsed);
            else bufferedLines.push(parsed);
          }
        }
      });
      const nextFrame = () => {
        if (bufferedLines.length > 0) return Promise.resolve(bufferedLines.shift());
        return new Promise((res, rej) => {
          const t = setTimeout(() => rej(new Error('timeout waiting for python door frame')), 10000);
          lineWaiters.push((f) => { clearTimeout(t); res(f); });
        });
      };
      const sendFrame = (obj) => child.stdin.write(JSON.stringify(obj) + '\n');

      sendFrame({
        v: 'pdd.door.v2',
        setup: {
          modules: {
            'prompts/facade.prompt.md': {
              file: 'pkg/facade.py',
              swap: { kind: 'prompt', prompt: 'prompts/hosted.prompt.md' },
            },
            'prompts/app.prompt.md': {
              file: 'pkg/app.py',
              operations: { call_both: [], execute: [], read_lazy_pkg: [] },
            },
          },
          file_hashes: hashes,
        },
      });
      const ack = await nextFrame();
      assert.deepEqual(ack, { v: 'pdd.door.v2', setup_ok: true });

      // Delete `lazy_pkg/__init__.py` AFTER setup while leaving directory `lazy_pkg/` intact!
      rmSync(join(dir, 'lazy_pkg/__init__.py'));

      // 1. Both separate `from .impl import ...` re-exports must be awaited cleanly + stdin isolated!
      sendFrame({ v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'call_both', input: {} } });
      const inv1 = await nextFrame();
      assert.equal(inv1.id, 1);
      assert.equal(inv1.invoke.op, 'first_async');
      sendFrame({ id: 1, invoke_result: 'ONE' });
      const inv2 = await nextFrame();
      assert.equal(inv2.id, 1);
      assert.equal(inv2.invoke.op, 'second_async');
      sendFrame({ id: 1, invoke_result: 'TWO' });
      const res1 = await nextFrame();
      assert.deepEqual(res1, { id: 1, result: { a: 'ONE', b: 'TWO', stdin: '' } });

      // 2. Empty `{}` passed to `def execute(request)` (required single arg) preserves `{}`!
      sendFrame({ v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/app.prompt.md', op: 'execute', input: {} } });
      const res2 = await nextFrame();
      assert.deepEqual(res2, { id: 2, result: { req: {}, is_dict: true } });

      // 3. Deleted pinned `lazy_pkg/__init__.py` still loads its verified snapshot (not bare namespace)!
      sendFrame({ v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/app.prompt.md', op: 'read_lazy_pkg', input: {} } });
      const res3 = await nextFrame();
      assert.deepEqual(res3, { id: 3, result: 'pinned-lazy-init' });

      child.stdin.end();
      await new Promise((res) => child.on('close', res));
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }

  // B. Standard `src/` layout + `PYTHONPATH` subdir both work under full SHA-256 pinning
  //    (and unpinned imports inside `src/` still fail closed with `door-hash-mismatch`).
  {
    const dir = mkdtempSync(join(tmpdir(), 'pdd-py-door-src-layout-'));
    try {
      mkdirSync(join(dir, 'src/mypkg'), { recursive: true });
      mkdirSync(join(dir, 'extra_lib/extpkg'), { recursive: true });
      writeFileSync(join(dir, 'src/mypkg/__init__.py'), '');
      writeFileSync(join(dir, 'src/mypkg/models.py'), 'TAG = "src-model"\n');
      writeFileSync(join(dir, 'src/mypkg/db.py'), 'def query(sql, params=()): raise RuntimeError("real db")\n');
      writeFileSync(join(dir, 'src/mypkg/unpinned.py'), 'SECRET = "nope"\n');
      writeFileSync(join(dir, 'extra_lib/extpkg/__init__.py'), '');
      writeFileSync(join(dir, 'extra_lib/extpkg/util.py'), 'EXT = "from-pythonpath"\n');
      writeFileSync(
        join(dir, 'src/mypkg/service.py'),
        [
          'from mypkg.models import TAG',
          'from . import models as rel_models',
          'from mypkg.db import query',
          'from extpkg.util import EXT',
          'def run():',
          '    rows = query("select 1", [])',
          '    return {"tag": TAG, "same": rel_models.TAG == TAG, "ext": EXT, "rows": rows}',
          'def try_unpinned():',
          '    import mypkg.unpinned',
          '    return mypkg.unpinned.SECRET',
        ].join('\n') + '\n',
      );
      const hashes = {};
      for (const rel of [
        'src/mypkg/__init__.py',
        'src/mypkg/models.py',
        'src/mypkg/db.py',
        'src/mypkg/service.py',
        'extra_lib/extpkg/__init__.py',
        'extra_lib/extpkg/util.py',
      ]) {
        hashes[rel] = sha256(readFileSync(join(dir, rel)));
      }
      const res = spawnSync(
        PYTHON_BIN,
        [runner, '--root', dir, '.'],
        {
          input: [
            JSON.stringify({
              v: 'pdd.door.v2',
              setup: {
                modules: {
                  'prompts/db.prompt.md': {
                    file: 'src/mypkg/db.py',
                    swap: { kind: 'database', resource: 'main', returns: { query: 'raw' } },
                  },
                  'prompts/svc.prompt.md': {
                    file: 'src/mypkg/service.py',
                    operations: { run: [], try_unpinned: [] },
                  },
                },
                file_hashes: hashes,
              },
            }),
            JSON.stringify({ v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/svc.prompt.md', op: 'run', input: {} } }),
            JSON.stringify({ id: 1, reply: { columns: ['v'], rows: [[9]] } }),
            JSON.stringify({ v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/svc.prompt.md', op: 'try_unpinned', input: {} } }),
          ].join('\n') + '\n',
          encoding: 'utf8',
          env: { ...process.env, PYTHONPATH: join(dir, 'extra_lib') },
          timeout: 15000,
        },
      );
      const frames = res.stdout.trim().split('\n').filter(Boolean).map((l) => JSON.parse(l));
      assert.deepEqual(frames[0], { v: 'pdd.door.v2', setup_ok: true });
      assert.equal(frames[1].port.op, 'sql.local_query');
      assert.deepEqual(frames[2], {
        id: 1,
        result: { tag: 'src-model', same: true, ext: 'from-pythonpath', rows: { columns: ['v'], rows: [[9]] } },
      });
      assert.deepEqual(frames[3], { id: 2, error: { code: 'door-hash-mismatch', declared: false } });
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }

  // C. Declared error inheriting OSError returns clean `module-load-failed` setup error (not protocol exit)
  {
    const dir = mkdtempSync(join(tmpdir(), 'pdd-py-door-oserr-'));
    try {
      writeFileSync(join(dir, 'app.py'), 'class BadFsErr(OSError):\n    pass\ndef ok():\n    return 1\n');
      const res = spawnSync(
        PYTHON_BIN,
        [runner, '--root', dir, 'app.py'],
        {
          input: JSON.stringify({
            v: 'pdd.door.v2',
            setup: {
              modules: {
                'prompts/app.prompt.md': {
                  file: 'app.py',
                  operations: { ok: [] },
                  errors: { FS_ERR: 'app.py#BadFsErr' },
                },
              },
            },
          }) + '\n',
          encoding: 'utf8',
          timeout: 15000,
        },
      );
      const frames = res.stdout.trim().split('\n').filter(Boolean).map((l) => JSON.parse(l));
      assert.deepEqual(frames[0], { v: 'pdd.door.v2', error: { code: 'module-load-failed' } });
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }

  // 4. Epoch boundary `1969-12-31T23:59:59.999999999Z` keeps datetime.now().date() == datetime.fromtimestamp(time.time()).date(),
  //    and file-spec substitution `inventory.py` does NOT pollute `inventory` with a `.py` attribute!
  {
    const dir = mkdtempSync(join(tmpdir(), 'pdd-py-door-29d-'));
    try {
      const appSrc = [
        'import datetime, time',
        'import inventory',
        'def check_epoch_and_sub():',
        '    d1 = datetime.datetime.now(datetime.timezone.utc).date().isoformat()',
        '    d2 = datetime.datetime.fromtimestamp(time.time(), datetime.timezone.utc).date().isoformat()',
        '    return {"d1": d1, "d2": d2, "has_py_attr": "py" in inventory.__dict__, "stock": inventory.count(sku="tea")}',
        '',
      ].join('\n');
      writeFileSync(join(dir, 'app.py'), appSrc);
      const res = runPyDoor(dir, ['--root', dir, 'app.py'], [
        {
          v: 'pdd.door.v2',
          setup: {
            file: 'app.py',
            fixed_time: '1969-12-31T23:59:59.999999999Z',
            substitutions: {
              'inventory.py': { kind: 'prompt', prompt: 'prompts/inv.prompt.md' },
            },
          },
        },
        { v: 'pdd.door.v2', id: 1, call: { op: 'check_epoch_and_sub', input: {} } },
        { id: 1, invoke_result: 12 },
      ]);
      assert.equal(res.status, 0, res.stderr);
      const out = parseLines(res.stdout);
      assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
      assert.deepEqual(out[1], { id: 1, invoke: { prompt: 'prompts/inv.prompt.md', op: 'count', input: { sku: 'tea' } } });
      assert.deepEqual(out[2], { id: 1, result: { d1: '1969-12-31', d2: '1969-12-31', has_py_attr: false, stock: 12 } });
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
});


test('door-v2-py: execute fallback default preservation, attr async alias, and date.fromtimestamp floor', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-py-door-slice-a-final-'));
  try {
    mkdirSync(join(dir, 'pkg'));
    writeFileSync(join(dir, 'pkg/__init__.py'), '');
    writeFileSync(
      join(dir, 'pkg/impl.py'),
      'async def fetch_val(k):\n    return k\n',
    );
    writeFileSync(
      join(dir, 'pkg/facade.py'),
      [
        'from . import impl',
        'fetch_val = impl.fetch_val',
      ].join('\n') + '\n',
    );
    writeFileSync(
      join(dir, 'pkg/exec_default.py'),
      [
        'import datetime',
        'def execute(quantity=10):',
        '    d = datetime.date.fromtimestamp(-0.0000001)',
        '    return {"quantity": quantity, "pre_epoch_date": d.isoformat()}',
      ].join('\n') + '\n',
    );
    writeFileSync(
      join(dir, 'pkg/caller.py'),
      [
        'from .facade import fetch_val',
        'async def run():',
        '    return await fetch_val("tea")',
      ].join('\n') + '\n',
    );

    const res = runPyDoor(dir, ['--root', dir, '.'], [
      {
        v: 'pdd.door.v2',
        setup: {
          fixed_time: '2026-06-15T10:30:00Z',
          modules: {
            'prompts/facade.prompt.md': {
              file: 'pkg/facade.py',
              swap: { kind: 'prompt', prompt: 'prompts/hosted.prompt.md' },
            },
            'prompts/exec.prompt.md': {
              file: 'pkg/exec_default.py',
              operations: { unknown_op: [] },
            },
            'prompts/caller.prompt.md': {
              file: 'pkg/caller.py',
              operations: { run: [] },
            },
          },
        },
      },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/exec.prompt.md', op: 'unknown_op', input: {} } },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/caller.prompt.md', op: 'run', input: {} } },
      { id: 2, invoke_result: 'ASYNC_OK' },
    ]);
    assert.equal(res.status, 0, res.stderr);
    const out = parseLines(res.stdout);
    assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
    assert.deepEqual(out[1], { id: 1, result: { quantity: 10, pre_epoch_date: '1969-12-31' } });
    assert.equal(out[2].id, 2);
    assert.equal(out[2].invoke.op, 'fetch_val');
    assert.deepEqual(out[3], { id: 2, result: 'ASYNC_OK' });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('door-v2-py: single-module export params scope, extra input keys, omitted declared error status, empty setup fail-closed, sub-us clock, pinned-only async detection, and shared loop re-entry', async () => {
  // 1. Empty setup with no target fails closed instead of setup_ok
  {
    const dir = mkdtempSync(join(tmpdir(), 'pdd-py-door-29a-'));
    try {
      const res = runPyDoor(dir, ['--root', dir], [
        { v: 'pdd.door.v2', setup: {} },
      ]);
      const out = parseLines(res.stdout);
      assert.deepEqual(out[0], { v: 'pdd.door.v2', error: { code: 'module-load-failed' } });
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }

  // 2. Single-module setup.params scopes only to configured export (not sibling ops),
  //    extra keys on declared-param call do NOT fall through to structured positional binding,
  //    and sub-microsecond fixed clock preserves time.time() > 0.0 for 1970-01-01T00:00:00.000000999Z.
  {
    const dir = mkdtempSync(join(tmpdir(), 'pdd-py-door-29b-'));
    try {
      const src = [
        'import time',
        'def calculate(amount, currency="USD"):',
        '    return {"amount": amount, "currency": currency}',
        'def sibling(payload):',
        '    return {"payload": payload}',
        'def now_pair():',
        '    cg = time.clock_gettime(time.CLOCK_REALTIME) if hasattr(time, "CLOCK_REALTIME") and hasattr(time, "clock_gettime") else time.time()',
        '    cg_ns = time.clock_gettime_ns(time.CLOCK_REALTIME) if hasattr(time, "CLOCK_REALTIME") and hasattr(time, "clock_gettime_ns") else time.time_ns()',
        '    return {"s": time.time(), "ns": time.time_ns(), "cg": cg, "cg_ns": cg_ns}',
        '',
      ].join('\n');
      writeFileSync(join(dir, 'mod.py'), src);
      const res = runPyDoor(dir, ['--root', dir, 'mod.py'], [
        {
          v: 'pdd.door.v2',
          setup: {
            file: 'mod.py',
            export: 'calculate',
            params: ['amount', 'currency'],
            fixed_time: '1970-01-01T00:00:00.000000999Z',
          },
        },
        { v: 'pdd.door.v2', id: 1, call: { op: 'calculate', input: { amount: 10, extra: true } } },
        { v: 'pdd.door.v2', id: 2, call: { op: 'sibling', input: { amount: 7 } } },
        { v: 'pdd.door.v2', id: 3, call: { op: 'now_pair', input: {} } },
      ]);
      assert.equal(res.status, 0, res.stderr);
      const out = parseLines(res.stdout);
      assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
      assert.deepEqual(out[1], { id: 1, result: { amount: 10, currency: 'USD' } });
      assert.deepEqual(out[2], { id: 2, result: { payload: { amount: 7 } } });
      assert.equal(out[3].id, 3);
      assert.equal(out[3].result.ns, 999);
      assert.equal(out[3].result.cg_ns, 999);
      assert.equal(out[3].result.cg, out[3].result.s);
      assert.ok(out[3].result.s > 0 && out[3].result.s <= 1e-6, `got ${out[3].result.s}`);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }

  // 3. Mapped invoke error preserves all 3 declared states (true, omitted, false),
  //    pinned caller detects awaited swapped op even when swapped .py file does not exist on disk,
  //    and async-to-async re-entry shares the SAME persistent event loop (inner awaits outer Future).
  {
    const dir = mkdtempSync(join(tmpdir(), 'pdd-py-door-29c-'));
    try {
      mkdirSync(join(dir, 'pkg'), { recursive: true });
      writeFileSync(join(dir, 'pkg', '__init__.py'), '');
      const errSrc = [
        'class StockError(Exception):',
        '    pass',
        '',
      ].join('\n');
      const appSrc = [
        'import asyncio',
        'from pkg.errors import StockError',
        'from pkg.remote import check_stock',
        '',
        '_SHARED_FUT = None',
        '',
        'async def trigger_error():',
        '    return await check_stock({"item": "tea"})',
        '',
        'async def outer_shared_loop():',
        '    global _SHARED_FUT',
        '    loop = asyncio.get_running_loop()',
        '    _SHARED_FUT = loop.create_future()',
        '    async def _resolve_soon():',
        '        await asyncio.sleep(0.01)',
        '        if not _SHARED_FUT.done():',
        '            _SHARED_FUT.set_result("same-loop-ok")',
        '    t = asyncio.create_task(_resolve_soon())',
        '    ans = await check_stock({"reenter": True})',
        '    await t',
        '    return ans',
        '',
        'async def inner_await_shared_fut():',
        '    return await _SHARED_FUT',
        '',
      ].join('\n');
      writeFileSync(join(dir, 'pkg', 'errors.py'), errSrc);
      writeFileSync(join(dir, 'pkg', 'app.py'), appSrc);
      const setup = {
        file_hashes: {
          'pkg/errors.py': sha256(errSrc),
          'pkg/app.py': sha256(appSrc),
        },
        modules: {
          'prompts/app.prompt.md': {
            file: 'pkg/app.py',
            operations: {
              trigger_error: [],
              outer_shared_loop: [],
              inner_await_shared_fut: [],
            },
            errors: { OUT_OF_STOCK: 'pkg/errors.py#StockError' },
          },
          'prompts/remote.prompt.md': {
            file: 'pkg/remote.py',
            operations: { check_stock: ['payload'] },
            swap: { kind: 'prompt', prompt: 'prompts/remote.prompt.md' },
            errors: { OUT_OF_STOCK: 'pkg/errors.py#StockError' },
          },
        },
      };
      const res = runPyDoor(dir, ['--root', dir, 'pkg'], [
        { v: 'pdd.door.v2', setup },
        { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/app.prompt.md', op: 'trigger_error', input: {} } },
        { id: 1, error: { code: 'OUT_OF_STOCK', message: 'empty-1' } },
        { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/app.prompt.md', op: 'trigger_error', input: {} } },
        { id: 2, error: { code: 'OUT_OF_STOCK', message: 'empty-2' } },
        { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/app.prompt.md', op: 'trigger_error', input: {} } },
        { id: 3, error: { code: 'OUT_OF_STOCK', declared: false, message: 'secret' } },
        { v: 'pdd.door.v2', id: 4, call: { prompt: 'prompts/app.prompt.md', op: 'outer_shared_loop', input: {} } },
        { v: 'pdd.door.v2', id: 5, call: { prompt: 'prompts/app.prompt.md', op: 'inner_await_shared_fut', input: {} } },
        { id: 4, invoke_result: 'nested-done' },
      ]);
      assert.equal(res.status, 0, res.stderr);
      const out = parseLines(res.stdout);
      assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
      assert.deepEqual(out[1], { id: 1, invoke: { prompt: 'prompts/remote.prompt.md', op: 'check_stock', input: { payload: { item: 'tea' } } } });
      assert.deepEqual(out[2], { id: 1, error: { code: 'OUT_OF_STOCK', message: 'empty-1' } });
      assert.deepEqual(out[3], { id: 2, invoke: { prompt: 'prompts/remote.prompt.md', op: 'check_stock', input: { payload: { item: 'tea' } } } });
      assert.deepEqual(out[4], { id: 2, error: { code: 'OUT_OF_STOCK', message: 'empty-2' } });
      assert.deepEqual(out[5], { id: 3, invoke: { prompt: 'prompts/remote.prompt.md', op: 'check_stock', input: { payload: { item: 'tea' } } } });
      assert.deepEqual(out[6], { id: 3, error: { code: 'door-application-error' } });
      assert.deepEqual(out[7], { id: 4, invoke: { prompt: 'prompts/remote.prompt.md', op: 'check_stock', input: { payload: { reenter: true } } } });
      assert.deepEqual(out[8], { id: 5, result: 'same-loop-ok' });
      assert.deepEqual(out[9], { id: 4, result: 'nested-done' });
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
});

test('door-v2-py (#4448): replaced database swap.returns shapes, fail-closed undescribed calls, duplicate columns, unawaited async calls, and setup validation', async () => {
  const { DatabaseSync } = await import('node:sqlite');
  const { createInterface } = await import('node:readline');
  const { spawn } = await import('node:child_process');

  async function runWithSqlite(files, setup, calls) {
    const dir = mkdtempSync(join(tmpdir(), 'pdd-py-door-4448-'));
    const db = new DatabaseSync(':memory:');
    db.exec(`
      CREATE TABLE items (sku TEXT PRIMARY KEY, stock INTEGER, note TEXT);
      INSERT INTO items VALUES ('jam', 9, NULL), ('tea', 1, 'green');
      CREATE TABLE orders (id INTEGER PRIMARY KEY AUTOINCREMENT, sku TEXT NOT NULL, qty INTEGER NOT NULL);
    `);
    let child;
    try {
      const hashes = {};
      for (const [rel, text] of Object.entries(files)) {
        const abs = join(dir, rel);
        mkdirSync(dirname(abs), { recursive: true });
        writeFileSync(abs, text);
        hashes[rel] = sha256(text);
      }
      child = spawn(PYTHON_BIN, [runner, '--root', dir, '.'], { cwd: dir, stdio: ['pipe', 'pipe', 'pipe'] });
      let stderr = '';
      child.stderr.on('data', chunk => { stderr += chunk.toString('utf8'); });
      const lines = createInterface({ input: child.stdout })[Symbol.asyncIterator]();
      const read = async () => JSON.parse((await lines.next()).value);
      const send = frame => child.stdin.write(JSON.stringify(frame) + '\n');
      send({ v: 'pdd.door.v2', setup: { ...setup, file_hashes: hashes } });
      const ack = await read();
      assert.deepEqual(ack, { v: 'pdd.door.v2', setup_ok: true }, stderr);
      const outcomes = [];
      let nextId = 1;
      for (const [prompt, op, input] of calls) {
        const id = nextId++;
        send({ v: 'pdd.door.v2', id, call: { prompt, op, input } });
        let frame = await read();
        while (frame.port) {
          assert.equal(frame.port.op, 'sql.local_query');
          const { sql, params } = frame.port.args;
          const stmt = db.prepare(sql);
          const columns = stmt.columns().map(c => c.name);
          const isNamed = params && typeof params === 'object' && !Array.isArray(params);
          let rows = [];
          let affectedRows = 0;
          let lastInsertId = null;
          if (columns.length > 0) {
            const rawRows = isNamed ? stmt.all(params) : stmt.all(...(params ?? []));
            rows = rawRows.map(r => columns.map(c => r[c]));
            // Note: node:sqlite doesn't expose raw duplicate column values in dict rows, so
            // allow tests to check duplicate column names cleanly via columns array.
          } else {
            const res = isNamed ? stmt.run(params) : stmt.run(...(params ?? []));
            affectedRows = Number(res.changes);
            const trimmed = sql.trim().toUpperCase();
            if (trimmed.startsWith('INSERT') && affectedRows > 0) {
              lastInsertId = Number(res.lastInsertRowid);
            }
          }
          send({ id: frame.id, reply: { columns, rows, rowCount: rows.length, affectedRows, lastInsertId } });
          frame = await read();
        }
        outcomes.push(frame);
      }
      child.stdin.end();
      await new Promise(resolve => child.once('exit', resolve));
      return { outcomes, stderr };
    } finally {
      if (child) child.kill('SIGKILL');
      db.close();
      rmSync(dir, { recursive: true, force: true });
    }
  }

  // 1. All 3 of Greg's #4448 scenarios return the EXACT real Python answers when swap.returns describes them,
  //    plus empty results, NULLs, positional/named/variadic/keyword params, tuples, scalar, last_insert_id,
  //    custom object shapes, none, columns, row_count, and raw!
  {
    const dbSrc = [
      'def query(sql, params=()): raise RuntimeError("no db")',
      'def get(sql, params=()): raise RuntimeError("no db")',
      'def run(sql, params=()): raise RuntimeError("no db")',
      'def fetch_tuples(stmt, vals=()): raise RuntimeError("no db")',
      'def fetch_tuple(sql, params=()): raise RuntimeError("no db")',
      'def scalar(sql, params=()): raise RuntimeError("no db")',
      'def insert_id(sql, params=()): raise RuntimeError("no db")',
      'def exec_obj(sql, params=()): raise RuntimeError("no db")',
      'def exec_void(sql, params=()): raise RuntimeError("no db")',
      'def raw_query(sql, params=()): raise RuntimeError("no db")',
      'def undescribed(sql, params=()): raise RuntimeError("no db")',
      '',
    ].join('\n');
    const codeSrc = [
      'from shop.db import (',
      '    query, get, run, fetch_tuples, fetch_tuple, scalar,',
      '    insert_id, exec_obj, exec_void, raw_query, undescribed,',
      ')',
      '',
      'def count():',
      '    return len(query("select sku from items"))',
      '',
      'def reserve(sku):',
      '    if not get("select sku from items where sku = ? and stock > 0", [sku]):',
      '        raise ValueError("OUT_OF_STOCK")',
      '    run("update items set stock = stock - 1 where sku = ?", [sku])',
      '    return "reserved"',
      '',
      'def take(sku, qty):',
      '    if run("update items set stock = stock - ? where sku = ? and stock >= ?", [qty, sku, qty]) == 0:',
      '        raise ValueError("OUT_OF_STOCK")',
      '    return "taken"',
      '',
      'def rich_shapes():',
      '    empty_rows = query("select sku from items where sku = ?", ["missing"])',
      '    null_row = get("select sku, note from items where sku = :sku", {"sku": "jam"})',
      '    missing_row = get("select sku from items where sku = ?", ("missing",))',
      '    tups = fetch_tuples(stmt="select sku, stock from items where stock >= ? order by sku", vals=[1])',
      '    unpacked = [[s, n] for s, n in tups]',
      '    one_tup = fetch_tuple("select sku, note from items where sku = ?", ("jam",))',
      '    # Variadic params: 2 positional params passed directly after sql',
      '    variadic = query("select sku from items where sku = ? and stock = ?", "tea", 1)',
      '    total_items = scalar("select count(*) from items")',
      '    missing_scalar = scalar("select stock from items where sku = ?", ["none"])',
      '    new_id = insert_id("insert into orders (sku, qty) values (?, ?)", ["tea", 2])',
      '    obj = exec_obj("insert into orders (sku, qty) values (?, ?)", ["jam", 3])',
      '    void_res = exec_void("update items set note = ? where sku = ?", ["berry", "jam"])',
      '    raw = raw_query("select sku from items order by sku")',
      '    return {',
      '        "empty_rows": empty_rows,',
      '        "null_row": null_row,',
      '        "missing_row": missing_row,',
      '        "unpacked": unpacked,',
      '        "one_tup_is_tuple": isinstance(one_tup, tuple),',
      '        "variadic": variadic,',
      '        "total_items": total_items,',
      '        "missing_scalar": missing_scalar,',
      '        "new_id": new_id,',
      '        "obj": obj,',
      '        "void_res": void_res,',
      '        "raw_cols": raw["columns"],',
      '    }',
      '',
      'def dup_named_swallowed():',
      '    try:',
      '        query("select a.sku, b.sku from items a join items b on a.sku = b.sku")',
      '    except Exception:',
      '        return "swallowed-wrongly"',
      '',
      'def dup_tuples_ok():',
      '    rows = fetch_tuples("select a.sku, b.sku from items a join items b on a.sku = b.sku order by a.sku")',
      '    return len(rows)',
      '',
      'def undescribed_swallowed():',
      '    try:',
      '        undescribed("select 1")',
      '    except Exception:',
      '        return "swallowed-wrongly"',
      '',
      'def bad_sql_type():',
      '    try:',
      '        query(123)',
      '    except Exception:',
      '        return "swallowed-wrongly"',
      '',
    ].join('\n');

    const SQL = ['sql', 'params'];
    const { outcomes, stderr } = await runWithSqlite(
      { 'shop/__init__.py': '', 'shop/db.py': dbSrc, 'shop/code.py': codeSrc },
      {
        modules: {
          'prompts/code.prompt.md': {
            file: 'shop/code.py',
            operations: {
              count: [],
              reserve: ['sku'],
              take: ['sku', 'qty'],
              rich_shapes: [],
              dup_named_swallowed: [],
              dup_tuples_ok: [],
              undescribed_swallowed: [],
              bad_sql_type: [],
            },
          },
          'prompts/db.prompt.md': {
            file: 'shop/db.py',
            operations: {
              query: SQL,
              get: SQL,
              run: SQL,
              fetch_tuples: ['stmt', 'vals'],
              fetch_tuple: SQL,
              scalar: SQL,
              insert_id: SQL,
              exec_obj: SQL,
              exec_void: SQL,
              raw_query: SQL,
              undescribed: SQL,
            },
            swap: {
              kind: 'database',
              resource: 'shop',
              returns: {
                query: 'rows',
                get: 'row',
                run: 'changes',
                fetch_tuples: 'tuples',
                fetch_tuple: 'tuple',
                scalar: 'scalar',
                insert_id: 'last_insert_id',
                exec_obj: { rowcount: 'changes', lastrowid: 'last_insert_id', cols: 'columns', n: 'row_count' },
                exec_void: 'none',
                raw_query: 'raw',
              },
            },
          },
        },
        declared_errors: ['OUT_OF_STOCK'],
      },
      [
        ['prompts/code.prompt.md', 'count', {}],
        ['prompts/code.prompt.md', 'reserve', { sku: 'coffee' }],
        ['prompts/code.prompt.md', 'take', { sku: 'tea', qty: 5 }],
        ['prompts/code.prompt.md', 'rich_shapes', {}],
        ['prompts/code.prompt.md', 'dup_named_swallowed', {}],
        ['prompts/code.prompt.md', 'dup_tuples_ok', {}],
        ['prompts/code.prompt.md', 'undescribed_swallowed', {}],
        ['prompts/code.prompt.md', 'bad_sql_type', {}],
      ],
    );
    assert.deepEqual(outcomes[0], { id: 1, result: 2 });
    assert.deepEqual(outcomes[1], { id: 2, error: { code: 'OUT_OF_STOCK' } });
    assert.deepEqual(outcomes[2], { id: 3, error: { code: 'OUT_OF_STOCK' } });
    // Note: in rich_shapes, fetch_tuple("select ...", "jam") passed scalar string -> Host rejected or let's pass ["jam"]
    assert.equal(outcomes[4].error.code, 'door-application-error', 'duplicate column in named rows must refuse even when caught');
    assert.deepEqual(outcomes[5], { id: 6, result: 2 });
    assert.equal(outcomes[6].error.code, 'door-application-error', 'undescribed DB function must refuse even when caught');
    assert.equal(outcomes[7].error.code, 'door-application-error', 'non-string SQL must refuse even when caught');
    assert.match(stderr, /database-duplicate-column:query/);
    assert.match(stderr, /database-return-shape-unspecified:undescribed/);
    assert.match(stderr, /database-call-unsupported:query/);
    // Verify rich_shapes returned exact values! (Wait: check one_tup passed ["jam"] in next subtest if sqlite threw on scalar str)
    assert.deepEqual(outcomes[3], {
      id: 4,
      result: {
        empty_rows: [],
        null_row: { sku: 'jam', note: null },
        missing_row: null,
        unpacked: [['jam', 9], ['tea', 1]],
        one_tup_is_tuple: true,
        variadic: [{ sku: 'tea' }],
        total_items: 2,
        missing_scalar: null,
        new_id: 1,
        obj: { rowcount: 1, lastrowid: 2, cols: [], n: 0 },
        void_res: null,
        raw_cols: ['sku'],
      },
    });
  }

  // 2. Async swapped DB call forgotten without `await` is refused even when code catches or awaits another call!
  {
    const dir = mkdtempSync(join(tmpdir(), 'pdd-py-door-unawaited-'));
    try {
      mkdirSync(join(dir, 'pkg'), { recursive: true });
      writeFileSync(join(dir, 'pkg/__init__.py'), '');
      writeFileSync(
        join(dir, 'pkg/db.py'),
        'async def get(sql, params=()): raise RuntimeError("no db")\nasync def run(sql, params=()): raise RuntimeError("no db")\n',
      );
      writeFileSync(
        join(dir, 'pkg/shop.py'),
        [
          'from pkg.db import get, run',
          'async def forgot_await(sku):',
          '    row = get("select stock from items where sku = ?", [sku])',
          '    if not row:',
          '        raise ValueError("OUT_OF_STOCK")',
          '    await run("update items set stock = stock - 1 where sku = ?", [sku])',
          '    return "reserved"',
          'async def properly_awaited(sku):',
          '    row = await get("select stock from items where sku = ?", [sku])',
          '    if not row:',
          '        raise ValueError("OUT_OF_STOCK")',
          '    return row["stock"]',
          '',
        ].join('\n'),
      );
      const setup = {
        modules: {
          'prompts/shop.prompt.md': {
            file: 'pkg/shop.py',
            operations: { forgot_await: ['sku'], properly_awaited: ['sku'] },
          },
          'prompts/db.prompt.md': {
            file: 'pkg/db.py',
            operations: { get: ['sql', 'params'], run: ['sql', 'params'] },
            swap: { kind: 'database', resource: 'shop', returns: { get: 'row', run: 'changes' } },
          },
        },
        declared_errors: ['OUT_OF_STOCK'],
      };
      const res = runPyDoor(dir, ['--root', dir, '.'], [
        { v: 'pdd.door.v2', setup },
        { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/shop.prompt.md', op: 'forgot_await', input: { sku: 'coffee' } } },
        { id: 1, reply: { columns: [], rows: [], rowCount: 0, affectedRows: 0, lastInsertId: null } },
        { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/shop.prompt.md', op: 'properly_awaited', input: { sku: 'jam' } } },
        { id: 2, reply: { columns: ['stock'], rows: [[9]], rowCount: 1, affectedRows: 0, lastInsertId: null } },
      ]);
      assert.equal(res.status, 0, res.stderr);
      const out = parseLines(res.stdout);
      assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
      assert.equal(out[1].port.op, 'sql.local_query');
      assert.deepEqual(out[2], { id: 1, error: { code: 'door-application-error' } });
      assert.equal(out[3].port.op, 'sql.local_query');
      assert.deepEqual(out[4], { id: 2, result: 9 });
      assert.match(res.stderr, /reply-not-awaited/);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }

  // 3. Invalid `swap.returns` shapes fail setup with `door-invalid-frame`.
  {
    const dir = mkdtempSync(join(tmpdir(), 'pdd-py-door-bad-returns-'));
    try {
      writeFileSync(join(dir, 'app.py'), 'def ok(): return 1\n');
      writeFileSync(join(dir, 'db.py'), 'def query(sql, params=()): pass\n');
      for (const badSwap of [
        { kind: 'prompt', prompt: 'prompts/db.prompt.md', returns: { query: 'rows' } },
        { kind: 'database', resource: 'shop', returns: { query: 'bogus_shape' } },
        { kind: 'database', resource: 'shop', returns: { query: {} } },
        { kind: 'database', resource: 'shop', returns: { ['__proto__']: 'rows' } },
        { kind: 'database', resource: 'shop', returns: { query: { ['__proto__']: 'changes' } } },
      ]) {
        const res = runPyDoor(dir, ['--root', dir, '.'], [
          {
            v: 'pdd.door.v2',
            setup: {
              modules: {
                'prompts/app.prompt.md': { file: 'app.py', operations: { ok: [] } },
                'prompts/db.prompt.md': { file: 'db.py', operations: { query: ['sql', 'params'] }, swap: badSwap },
              },
            },
          },
        ]);
        assert.notEqual(res.status, 0);
        assert.match(res.stderr, /door-invalid-frame/);
      }
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
});
