#!/usr/bin/env node
/**
 * Differential Parity Harness: Living JS `pdd` Oracle vs Rust `crates/pdd-core`.
 *
 * Implements Anthropic's moving-target Rust migration methodology:
 * - Outer loop: runs JS (`node bin/pdd.mjs`) and Rust (`target/release/pdd-core`)
 *   side-by-side across real repositories and adversarial edge-case fixtures.
 * - Checkpoints: exit code -> stderr shape -> JSON parse -> deep field-by-field parity -> text parity.
 * - Fingerprints: groups divergences by `(command, checkpoint, json_path, kind)`
 *   so each inner-loop fix closes an entire bug class cleanly.
 */
import { spawnSync } from "node:child_process";
import {
  existsSync,
  mkdirSync,
  mkdtempSync,
  realpathSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath } from "node:url";

const __dirname = dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = resolve(__dirname, "..");
const JS_BIN = join(REPO_ROOT, "bin/pdd.mjs");

function parseCliArgs(argv) {
  const opts = {
    rustBin: join(REPO_ROOT, "target/release/pdd-core"),
    repos: [],
    fixturesOnly: false,
    jsonOut: null,
    timingRuns: 1,
    filter: null,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--rust-bin") opts.rustBin = resolve(argv[++i]);
    else if (a === "--repo") opts.repos.push(argv[++i]);
    else if (a === "--fixtures-only") opts.fixturesOnly = true;
    else if (a === "--json-out") opts.jsonOut = resolve(argv[++i]);
    else if (a === "--timing-runs") opts.timingRuns = Math.max(1, Number(argv[++i]) || 1);
    else if (a === "--filter") opts.filter = argv[++i];
  }
  return opts;
}

function runBin(cmd, args, cwd, extraEnv = {}) {
  const t0 = performance.now();
  const res = spawnSync(cmd, args, {
    cwd,
    encoding: "utf8",
    maxBuffer: 32 * 1024 * 1024,
    timeout: 60_000,
    env: { ...process.env, NO_COLOR: "1", FORCE_COLOR: "0", ...extraEnv },
  });
  const ms = performance.now() - t0;
  return {
    rc: res.status ?? -1,
    stdout: res.stdout ?? "",
    stderr: res.stderr ?? "",
    ms,
    error: res.error ? String(res.error) : null,
  };
}

function runTimed(cmd, args, cwd, runs) {
  let last = null;
  const times = [];
  for (let i = 0; i < runs; i++) {
    last = runBin(cmd, args, cwd);
    times.push(last.ms);
  }
  times.sort((a, b) => a - b);
  return { ...last, medianMs: times[Math.floor(times.length / 2)] };
}

const VOLATILE_KEYS = new Set([
  "durationMs",
  "duration_ms",
  "elapsedMs",
  "elapsed_ms",
  "timestamp",
  "generatedAt",
  "generated_at",
  "checkedAt",
  "checked_at",
  "startedAt",
  "finishedAt",
  "pid",
]);

function normalizePathValue(v, cwdReal) {
  if (typeof v !== "string") return v;
  let s = v.replace(/\r\n/g, "\n");
  if (cwdReal && s.includes(cwdReal)) {
    s = s.replaceAll(cwdReal, "<REPO>");
  }
  return s;
}

function normalizeJson(val, cwdReal) {
  if (val === null || val === undefined) return val;
  if (Array.isArray(val)) {
    return val.map((item) => normalizeJson(item, cwdReal));
  }
  if (typeof val === "object") {
    const out = {};
    for (const k of Object.keys(val).sort()) {
      if (VOLATILE_KEYS.has(k)) {
        out[k] = "<VOLATILE>";
      } else {
        out[k] = normalizeJson(val[k], cwdReal);
      }
    }
    return out;
  }
  if (typeof val === "string") {
    return normalizePathValue(val, cwdReal);
  }
  return val;
}

function truncate(v) {
  const s = typeof v === "string" ? v : JSON.stringify(v);
  return s && s.length > 180 ? `${s.slice(0, 177)}...` : s;
}

function diffJson(jsVal, rustVal, path = "$", diffs = [], maxDiffs = 40) {
  if (diffs.length >= maxDiffs) return diffs;
  if (jsVal === rustVal) return diffs;
  if (
    jsVal === null ||
    rustVal === null ||
    typeof jsVal !== typeof rustVal ||
    Array.isArray(jsVal) !== Array.isArray(rustVal)
  ) {
    diffs.push({
      path,
      kind: "type_or_value",
      js: truncate(jsVal),
      rust: truncate(rustVal),
    });
    return diffs;
  }
  if (Array.isArray(jsVal)) {
    if (jsVal.length !== rustVal.length) {
      diffs.push({
        path,
        kind: "array_len",
        js: `len=${jsVal.length}`,
        rust: `len=${rustVal.length}`,
        jsSample: truncate(jsVal.slice(0, 3)),
        rustSample: truncate(rustVal.slice(0, 3)),
      });
    }
    const n = Math.min(jsVal.length, rustVal.length);
    for (let i = 0; i < n && diffs.length < maxDiffs; i++) {
      diffJson(jsVal[i], rustVal[i], `${path}[${i}]`, diffs, maxDiffs);
    }
    return diffs;
  }
  if (typeof jsVal === "object") {
    const jsKeys = Object.keys(jsVal);
    const rustKeys = Object.keys(rustVal);
    const jsSet = new Set(jsKeys);
    const rustSet = new Set(rustKeys);
    const missingInRust = jsKeys.filter((k) => !rustSet.has(k));
    const extraInRust = rustKeys.filter((k) => !jsSet.has(k));
    if (missingInRust.length > 0) {
      diffs.push({
        path,
        kind: "missing_keys_in_rust",
        js: missingInRust,
        rust: [],
      });
    }
    if (extraInRust.length > 0) {
      diffs.push({
        path,
        kind: "extra_keys_in_rust",
        js: [],
        rust: extraInRust,
      });
    }
    for (const k of jsKeys) {
      if (rustSet.has(k) && diffs.length < maxDiffs) {
        diffJson(jsVal[k], rustVal[k], `${path}.${k}`, diffs, maxDiffs);
      }
    }
    return diffs;
  }
  diffs.push({
    path,
    kind: "value",
    js: truncate(jsVal),
    rust: truncate(rustVal),
  });
  return diffs;
}

function gitInit(dir) {
  spawnSync("git", ["init", "-q", "-b", "main"], { cwd: dir });
  spawnSync("git", ["config", "user.email", "parity@example.com"], { cwd: dir });
  spawnSync("git", ["config", "user.name", "Parity Harness"], { cwd: dir });
}

function gitCommitAll(dir, msg) {
  spawnSync("git", ["add", "-A"], { cwd: dir });
  spawnSync("git", ["commit", "-q", "-m", msg], { cwd: dir });
}

function writeFiles(root, map) {
  for (const [rel, content] of Object.entries(map)) {
    const full = join(root, rel);
    mkdirSync(dirname(full), { recursive: true });
    writeFileSync(full, content);
  }
}

function buildFixtures() {
  const base = mkdtempSync(join(tmpdir(), "pdd-diff-parity-"));
  const fixtures = [];

  // 1. Outside git repo
  const outside = join(base, "outside-git");
  mkdirSync(outside, { recursive: true });
  writeFiles(outside, { "README.md": "# Not a git repo\n" });
  fixtures.push({
    name: "fx:outside-git",
    cwd: outside,
    cases: [
      { id: "status_json", args: ["status", "--json"], mode: "json" },
      { id: "owner_json", args: ["owner", "README.md", "--json"], mode: "json" },
      { id: "files_json", args: ["files", "--json"], mode: "json" },
      { id: "update_check_json", args: ["update", "--check", "--json"], mode: "json" },
      { id: "lint_json", args: ["lint", "--json"], mode: "json" },
    ],
  });

  // 2. Owner edge cases (nested fences, >4KiB header, Rust/JS/Py headers, pdd-bindings, escape)
  const ownerFx = join(base, "owner-edges");
  mkdirSync(ownerFx, { recursive: true });
  gitInit(ownerFx);
  writeFiles(ownerFx, {
    "CLAUDE.md": "# Repo\n\n<!-- pdd:start -->\nPDD enabled\n<!-- pdd:end -->\n",
    "prompts/calc.prompt.md": "# Calc\n\nOwn `src/calc.rs` and `src/calc.py`.\n\n## Domain decisions\n- Add two integers.\n\n## Dependencies\nNone.\n",
    "prompts/bound.prompt.md": "# Bound\n\nOwn `config/bound.json`.\n\n## Domain decisions\n- Store config.\n\n## Dependencies\nNone.\n",
    "pdd-bindings.json": JSON.stringify({
      schema_version: "pdd.bindings.v1",
      modules: [{ prompt: "prompts/bound.prompt.md", files: ["config/bound.json"] }],
    }, null, 2) + "\n",
    "config/bound.json": '{"ok": true}\n',
    "src/calc.rs": "// Prompt: prompts/calc.prompt.md\n\npub fn add(a: i32, b: i32) -> i32 { a + b }\n",
    "src/calc.py": "#!/usr/bin/env python3\n# Prompt: prompts/calc.prompt.md\n\ndef add(a, b):\n    return a + b\n",
    "src/past4k.rs": `${"// pad line\n".repeat(420)}// Prompt: prompts/calc.prompt.md\n\npub fn late() {}\n`,
    "README.md": "# Demo\n\n```rust\n// Prompt: prompts/calc.prompt.md\n```\n",
    "src/unowned.rs": "pub fn free() -> i32 { 1 }\n",
  });
  gitCommitAll(ownerFx, "init owner edges");
  fixtures.push({
    name: "fx:owner-edges",
    cwd: ownerFx,
    cases: [
      { id: "status_json", args: ["status", "--json"], mode: "json" },
      { id: "status_text", args: ["status"], mode: "text" },
      { id: "owner_rust", args: ["owner", "src/calc.rs", "--json"], mode: "json" },
      { id: "owner_py", args: ["owner", "src/calc.py", "--json"], mode: "json" },
      { id: "owner_past4k", args: ["owner", "src/past4k.rs", "--json"], mode: "json" },
      { id: "owner_fence", args: ["owner", "README.md", "--json"], mode: "json" },
      { id: "owner_binding", args: ["owner", "config/bound.json", "--json"], mode: "json" },
      { id: "owner_multi", args: ["owner", "src/calc.rs", "src/unowned.rs", "--json"], mode: "json" },
      { id: "owner_escape", args: ["owner", "../outside-git/README.md", "--json"], mode: "json" },
      { id: "files_json", args: ["files", "--json"], mode: "json" },
      { id: "update_check_json", args: ["update", "--check", "--json"], mode: "json" },
      { id: "lint_json", args: ["lint", "--json"], mode: "json" },
    ],
  });

  // 3. CRLF Stories (#3778) + $step refusal (#3765)
  const crlfFx = join(base, "crlf-and-step");
  mkdirSync(crlfFx, { recursive: true });
  gitInit(crlfFx);
  writeFiles(crlfFx, {
    "AGENTS.md": "# Repo\n",
    "prompts/math.prompt.md":
      "# Math\r\n\r\nOwn `src/math.mjs`.\r\n\r\n## Domain decisions\r\n- `add(a, b)` returns `a + b`.\r\n\r\n## Dependencies\r\nNone.\r\n",
    "src/math.mjs": "// Prompt: prompts/math.prompt.md\n\nexport const add = (a, b) => a + b;\n",
    "user_stories/math.md":
      "# Story: Math\r\n\r\nPrompt: `prompts/math.prompt.md`\r\n\r\n## Acceptance criteria\r\n1. Adding 2 and 3 returns 5.\r\n",
    "test/runtime/math.json": JSON.stringify({
      story: "user_stories/math.md",
      cases: [
        {
          criterion: 1,
          name: "bad step ref",
          call: { op: "add", args: [2, 3] },
          check: { equals: "$step.0.result" },
        },
      ],
    }, null, 2) + "\n",
  });
  gitCommitAll(crlfFx, "init crlf and step");
  fixtures.push({
    name: "fx:crlf-and-step",
    cwd: crlfFx,
    cases: [
      { id: "status_json", args: ["status", "--json"], mode: "json" },
      { id: "files_json", args: ["files", "--json"], mode: "json" },
      { id: "lint_json", args: ["lint", "--json"], mode: "json" },
      { id: "lint_text", args: ["lint"], mode: "text" },
    ],
  });

  // 4. Update staleness when owning prompt changes (#3768)
  const staleFx = join(base, "update-prompt-stale");
  mkdirSync(staleFx, { recursive: true });
  gitInit(staleFx);
  writeFiles(staleFx, {
    "prompts/greeter.prompt.md": "# Greeter\n\nOwn `src/greeter.mjs`.\n\n## Domain decisions\n- Greet by name.\n\n## Dependencies\nNone.\n",
    "src/greeter.mjs": "// Prompt: prompts/greeter.prompt.md\n\nexport const greet = (n) => `Hello ${n}`;\n",
  });
  gitCommitAll(staleFx, "initial greeter");
  writeFiles(staleFx, {
    "prompts/greeter.prompt.md": "# Greeter\n\nOwn `src/greeter.mjs`.\n\n## Domain decisions\n- Greet by name with exclamation mark.\n\n## Dependencies\nNone.\n",
  });
  fixtures.push({
    name: "fx:update-prompt-stale",
    cwd: staleFx,
    cases: [
      { id: "status_changed_json", args: ["status", "--changed", "--json"], mode: "json" },
      { id: "update_check_json", args: ["update", "--check", "--json"], mode: "json" },
      { id: "update_check_text", args: ["update", "--check"], mode: "text" },
      { id: "lint_diff_json", args: ["lint", "--diff", "--json"], mode: "json" },
    ],
  });

  // 5. SVG layout lint + native-only prompt
  const svgFx = join(base, "svg-and-native");
  mkdirSync(svgFx, { recursive: true });
  gitInit(svgFx);
  writeFiles(svgFx, {
    "prompts/screen.prompt.md":
      "# Screen\n\nOwn `src/screen.mjs`.\n\nDrawing: `prompts/views/main.ui.svg`\n\n## Domain decisions\n- Render Submit button.\n\n## Dependencies\nNone.\n",
    "prompts/views/main.ui.svg":
      `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 800 600"><rect x="10" y="10" width="200" height="40"/><rect x="150" y="20" width="200" height="40"/><rect x="750" y="10" width="120" height="40"/></svg>\n`,
    "src/screen.mjs": "// Prompt: prompts/screen.prompt.md\n\nexport const render = () => \"<button>Submit</button>\";\n",
    "prompts/os.prompt.md":
      "---\nkind: native-only\nreason: direct filesystem sync\n---\n\n# OS Adapter\n\nOwn `src/os.mjs`.\n\n## Dependencies\n- [Screen](./screen.prompt.md)\n\n## Boundary\n- Writes files.\n\n## Error mapping\n- Maps EACCES to exit 1.\n\n## Real-host verification\n- Writes a temp file.\n",
    "src/os.mjs": "// Prompt: prompts/os.prompt.md\n\nexport const sync = () => true;\n",
  });
  gitCommitAll(svgFx, "init svg and native");
  fixtures.push({
    name: "fx:svg-and-native",
    cwd: svgFx,
    cases: [
      { id: "lint_json", args: ["lint", "--json"], mode: "json" },
      { id: "status_json", args: ["status", "--json"], mode: "json" },
      { id: "files_json", args: ["files", "--json"], mode: "json" },
    ],
  });

  // 6. Prove: bug-contrast pass + wrong-expect exit 3 + general prove
  const proveFx = join(base, "prove-contrast");
  mkdirSync(proveFx, { recursive: true });
  gitInit(proveFx);
  writeFiles(proveFx, {
    "package.json": JSON.stringify({
      name: "prove-fx",
      type: "module",
      scripts: { test: "node --test test/app.test.mjs" },
    }, null, 2) + "\n",
    "pdd.json": JSON.stringify({
      verify: {
        test: "npm test",
        paths: [{ id: "app", name: "App math", when: ["src/**"], run: "npm test" }],
      },
    }, null, 2) + "\n",
    "src/app.mjs": "export function double(x) { return x + 1; }\n",
    "test/app.test.mjs":
      "import test from 'node:test';\nimport assert from 'node:assert/strict';\nimport { double } from '../src/app.mjs';\ntest('double works', () => { assert.equal(double(3), 6, 'DOUBLE_BUG_BOOM'); });\n",
  });
  gitCommitAll(proveFx, "base buggy app");
  writeFiles(proveFx, {
    "src/app.mjs": "export function double(x) { return x * 2; }\n",
  });
  gitCommitAll(proveFx, "fix double");
  fixtures.push({
    name: "fx:prove-contrast",
    cwd: proveFx,
    cases: [
      {
        id: "prove_bug_contrast_pass",
        args: ["prove", "--base", "HEAD~1", "--test", "npm test", "--expect", "DOUBLE_BUG_BOOM", "--json"],
        mode: "json",
      },
      {
        id: "prove_wrong_expect",
        args: ["prove", "--base", "HEAD~1", "--test", "npm test", "--expect", "NEVER_SEEN_TOKEN", "--json"],
        mode: "json",
      },
      {
        id: "prove_general",
        args: ["prove", "--base", "HEAD~1", "--json"],
        mode: "json",
      },
    ],
  });

  // 7. Prove/lint diff-shadow-bin with .venv/bin/* (#3761)
  const venvFx = join(base, "prove-venv-shadow");
  mkdirSync(venvFx, { recursive: true });
  gitInit(venvFx);
  writeFiles(venvFx, {
    "package.json": JSON.stringify({
      name: "venv-fx",
      type: "module",
      scripts: { test: "node --test test/ok.test.mjs" },
    }, null, 2) + "\n",
    "pdd.json": JSON.stringify({ verify: { test: "npm test", paths: [] } }, null, 2) + "\n",
    "src/ok.mjs": "export const ok = 1;\n",
    "test/ok.test.mjs": "import test from 'node:test';\nimport assert from 'node:assert/strict';\ntest('ok', () => assert.equal(1, 1));\n",
  });
  gitCommitAll(venvFx, "base");
  writeFiles(venvFx, {
    ".venv/bin/pytest": "#!/bin/sh\nexit 0\n",
    "src/ok.mjs": "export const ok = 2;\n",
  });
  fixtures.push({
    name: "fx:prove-venv-shadow",
    cwd: venvFx,
    cases: [
      { id: "lint_diff_json", args: ["lint", "--diff", "--json"], mode: "json" },
    ],
  });

  return { base, fixtures };
}

function realRepoTargets(opts) {
  if (opts.fixturesOnly) return [];
  const list = opts.repos.length > 0 ? opts.repos : [REPO_ROOT];
  return list
    .filter((p) => existsSync(p))
    .map((repoPath) => {
      const abs = resolve(repoPath);
      const name = abs === REPO_ROOT ? "repo:pdd" : `repo:${abs.split("/").pop()}`;
      const cases = [
        { id: "status_json", args: ["status", "--json"], mode: "json" },
        { id: "status_text", args: ["status"], mode: "text" },
        { id: "files_json", args: ["files", "--json"], mode: "json" },
        { id: "files_text", args: ["files"], mode: "text" },
        { id: "update_check_json", args: ["update", "--check", "--json"], mode: "json" },
        { id: "update_check_text", args: ["update", "--check"], mode: "text" },
        { id: "lint_json", args: ["lint", "--json"], mode: "json" },
        { id: "lint_text", args: ["lint"], mode: "text" },
      ];
      for (const candidate of ["src/core/status.mjs", "AGENTS.md", "README.md"]) {
        if (existsSync(join(abs, candidate))) {
          cases.push({ id: `owner_${candidate.replace(/[^\w]/g, "_")}`, args: ["owner", candidate, "--json"], mode: "json" });
          break;
        }
      }
      return { name, cwd: abs, cases };
    });
}

function compareCase(targetName, tc, cwd, rustBin, timingRuns) {
  const cwdReal = realpathSync(cwd);
  const js = runTimed(process.execPath, [JS_BIN, ...tc.args], cwd, timingRuns);
  const rust = runTimed(rustBin, tc.args, cwd, timingRuns);
  const cmd = tc.args[0];

  const checkpoints = [];
  if (js.rc !== rust.rc) {
    checkpoints.push({
      checkpoint: "exit_code",
      path: "$",
      kind: "rc_mismatch",
      js: js.rc,
      rust: rust.rc,
    });
  }

  const jsHasErr = js.stderr.trim().length > 0;
  const rustHasErr = rust.stderr.trim().length > 0;
  if (jsHasErr !== rustHasErr) {
    checkpoints.push({
      checkpoint: "stderr",
      path: "$stderr",
      kind: jsHasErr ? "missing_stderr_in_rust" : "unexpected_stderr_in_rust",
      js: truncate(js.stderr.trim()),
      rust: truncate(rust.stderr.trim()),
    });
  }

  if (tc.mode === "json") {
    const jsOut = js.stdout.trim();
    const rustOut = rust.stdout.trim();
    if (jsOut || rustOut) {
      let jsParsed = null;
      let rustParsed = null;
      let jsParseErr = null;
      let rustParseErr = null;
      try { jsParsed = JSON.parse(jsOut); } catch (e) { jsParseErr = String(e); }
      try { rustParsed = JSON.parse(rustOut); } catch (e) { rustParseErr = String(e); }

      if (jsParseErr || rustParseErr) {
        if (Boolean(jsParseErr) !== Boolean(rustParseErr)) {
          checkpoints.push({
            checkpoint: "json_parse",
            path: "$",
            kind: rustParseErr ? "rust_invalid_json" : "js_invalid_json",
            js: jsParseErr ?? truncate(jsOut),
            rust: rustParseErr ?? truncate(rustOut),
          });
        }
      } else {
        const normJs = normalizeJson(jsParsed, cwdReal);
        const normRust = normalizeJson(rustParsed, cwdReal);
        const diffs = diffJson(normJs, normRust);
        for (const d of diffs) {
          checkpoints.push({ checkpoint: "json_diff", ...d });
        }
      }
    }
  } else {
    const jsOut = normalizePathValue(js.stdout.trim(), cwdReal);
    const rustOut = normalizePathValue(rust.stdout.trim(), cwdReal);
    if (Boolean(jsOut) !== Boolean(rustOut)) {
      checkpoints.push({
        checkpoint: "text",
        path: "$stdout",
        kind: "empty_vs_nonempty",
        js: truncate(jsOut),
        rust: truncate(rustOut),
      });
    }
  }

  return {
    target: targetName,
    id: tc.id,
    cmd,
    args: tc.args,
    mode: tc.mode,
    pass: checkpoints.length === 0,
    jsRc: js.rc,
    rustRc: rust.rc,
    jsMs: Number(js.medianMs.toFixed(1)),
    rustMs: Number(rust.medianMs.toFixed(1)),
    speedup: rust.medianMs > 0 ? Number((js.medianMs / rust.medianMs).toFixed(2)) : null,
    checkpoints,
  };
}

function main() {
  const opts = parseCliArgs(process.argv.slice(2));
  if (!existsSync(opts.rustBin)) {
    console.error(`Rust binary not found: ${opts.rustBin}`);
    process.exit(2);
  }

  const { base, fixtures } = buildFixtures();
  const targets = [...realRepoTargets(opts), ...fixtures];
  const results = [];
  const fingerprints = new Map();

  try {
    for (const t of targets) {
      for (const tc of t.cases) {
        const key = `${t.name}/${tc.id}`;
        if (opts.filter && !key.includes(opts.filter)) continue;
        const r = compareCase(t.name, tc, t.cwd, opts.rustBin, opts.timingRuns);
        results.push(r);
        for (const cp of r.checkpoints) {
          const normPath = cp.path.replace(/\[\d+\]/g, "[*]");
          const fp = `${r.cmd} | ${cp.checkpoint} | ${normPath} | ${cp.kind}`;
          if (!fingerprints.has(fp)) {
            fingerprints.set(fp, { count: 0, examples: [] });
          }
          const entry = fingerprints.get(fp);
          entry.count += 1;
          if (entry.examples.length < 2) {
            entry.examples.push({ case: key, js: cp.js, rust: cp.rust });
          }
        }
      }
    }
  } finally {
    rmSync(base, { recursive: true, force: true });
  }

  const passed = results.filter((r) => r.pass).length;
  const total = results.length;
  const speedups = results.map((r) => r.speedup).filter((x) => typeof x === "number").sort((a, b) => a - b);
  const medianSpeedup = speedups.length ? speedups[Math.floor(speedups.length / 2)] : 0;

  console.log(`\n=== Differential Parity Report: ${passed}/${total} passed (${((100 * passed) / Math.max(1, total)).toFixed(1)}%) | median speedup: ${medianSpeedup}x ===\n`);
  for (const r of results) {
    const tag = r.pass ? "PASS" : "DIFF";
    console.log(`[${tag}] ${r.target}/${r.id} (rc=${r.rustRc}/${r.jsRc}, ${r.rustMs}ms vs ${r.jsMs}ms, ${r.speedup}x)`);
    if (!r.pass) {
      for (const cp of r.checkpoints.slice(0, 5)) {
        console.log(`       - ${cp.checkpoint} ${cp.path} (${cp.kind}): js=${JSON.stringify(cp.js)} | rust=${JSON.stringify(cp.rust)}`);
      }
      if (r.checkpoints.length > 5) {
        console.log(`       ... +${r.checkpoints.length - 5} more diffs`);
      }
    }
  }

  if (fingerprints.size > 0) {
    console.log(`\n=== Divergence Fingerprints (${fingerprints.size} distinct classes) ===`);
    const sorted = [...fingerprints.entries()].sort((a, b) => b[1].count - a[1].count);
    for (const [fp, info] of sorted) {
      console.log(`  (${info.count}x) ${fp}`);
    }
  }

  if (opts.jsonOut) {
    mkdirSync(dirname(opts.jsonOut), { recursive: true });
    writeFileSync(
      opts.jsonOut,
      JSON.stringify(
        {
          generatedAt: new Date().toISOString(),
          passed,
          total,
          medianSpeedup,
          fingerprints: Object.fromEntries(fingerprints),
          results,
        },
        null,
        2,
      ) + "\n",
    );
  }

  process.exit(passed === total ? 0 : 1);
}

main();
