import "./helpers/test-home.mjs";
import "./helpers/test-net-guard.mjs";
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { chmodSync, existsSync, mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { runCheck, runTry } from "../src/runtime-seam.mjs";
import { fakeRuntime, harbor, portsFor } from "./helpers/runtime-fake.mjs";

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const BIN = join(ROOT, "bin/pdd.mjs");

function makeTempRepo(t, files = {}) {
  const base = mkdtempSync(join(tmpdir(), "pdd-p0-alpha-"));
  const repo = join(base, "repo");
  const home = join(base, "home");
  const state = join(base, "state");
  const tmp = join(base, "tmp");
  mkdirSync(repo, { recursive: true });
  mkdirSync(home, { recursive: true });
  mkdirSync(state, { recursive: true });
  mkdirSync(tmp, { recursive: true });
  t.after(() => {
    for (const dir of [home, tmp, state, base]) {
      try { chmodSync(dir, 0o755); } catch {}
    }
    rmSync(base, { recursive: true, force: true });
  });
  for (const [rel, content] of Object.entries(files)) {
    const full = join(repo, rel);
    mkdirSync(dirname(full), { recursive: true });
    writeFileSync(full, typeof content === "string" ? content : `${JSON.stringify(content, null, 2)}\n`);
  }
  execFileSync("git", ["init", "-q"], { cwd: repo });
  execFileSync("git", ["add", "."], { cwd: repo });
  execFileSync("git", ["-c", "user.name=Test", "-c", "user.email=test@example.com", "commit", "-q", "--allow-empty", "-m", "init"], { cwd: repo });
  return { base, repo, home, state, tmp };
}

function makeStream() {
  let text = "";
  return {
    write(chunk) { text += String(chunk); return true; },
    get text() { return text; },
  };
}

function fakeGh(token = "gho_test_token_12345") {
  return args => {
    if (args[0] === "auth" && args[1] === "token") return { status: 0, stdout: `${token}\n`, stderr: "" };
    if (args[0] === "api" && args[1] === "user") return { status: 0, stdout: "tester 42\n", stderr: "" };
    return { status: 1, stdout: "", stderr: "unexpected gh args" };
  };
}

async function readRequestJson(init) {
  if (!init?.body) return {};
  if (init.body instanceof FormData) {
    const part = init.body.get("request");
    return part ? JSON.parse(await part.text()) : {};
  }
  if (typeof init.body === "string") return JSON.parse(init.body);
  return {};
}

function jsonResponse(body, status = 200) {
  return new Response(JSON.stringify(body), {
    status,
    headers: { "content-type": "application/json" },
  });
}

const PLAIN_DASHBOARD_REPO = {
  "prompts/dashboard.prompt.md": [
    "# Dashboard",
    "",
    "Render the portfolio dashboard and handle buy/sell events.",
    "",
    "## Operations",
    "- `render(input)` returns HTML.",
    "",
    "## Dependencies",
    "",
    "None.",
    "",
  ].join("\n"),
  "user_stories/portfolio.md": [
    "# Portfolio",
    "",
    "As a trader, I want to view my portfolio.",
    "",
    "## Acceptance criteria",
    "",
    "1. Renders the portfolio heading.",
    "",
  ].join("\n"),
  "tests/portfolio.json": {
    entry_path: "prompts/dashboard.prompt.md",
    steps: [
      { id: "s1", op: "render", input: {}, checks: { "1": [["result", "/html", "=", "Portfolio"]] } },
    ],
  },
};

const PLAIN_TEMPCONV_REPO = {
  "prompts/tempconv.prompt.md": [
    "# tempconv",
    "",
    "Command-line temperature converter CLI.",
    "",
    "## Operation",
    "export main(argv)",
    "",
    "Reads value, source unit, target unit from argv and writes converted temperature to stdout with exit_code 0.",
    "",
    "## Dependencies",
    "",
    "None.",
    "",
  ].join("\n"),
  "user_stories/tempconv.md": [
    "# Tempconv",
    "",
    "As a user, I want to convert temperatures from the CLI.",
    "",
    "## Acceptance criteria",
    "",
    "1. Converts 100 C to 212.0 F.",
    "",
  ].join("\n"),
  "tests/tempconv.json": {
    entry_path: "prompts/tempconv.prompt.md",
    steps: [
      {
        id: "s1",
        op: "main",
        input: { argv: ["100", "C", "F"] },
        checks: { "1": [["result", "/stdout", "=", "212.0 F\n"], ["result", "/exit_code", "=", 0]] },
      },
    ],
  },
};

test("#3742: pdd test reports missing or signed-out gh (exit 5) instead of interface-missing (exit 4) on plain-Markdown prompts", async t => {
  const fx = makeTempRepo(t, PLAIN_DASHBOARD_REPO);
  const gitBin = execFileSync("which", ["git"], { encoding: "utf8" }).trim();

  // 1. Real subprocess with PATH lacking `gh`
  const emptyBin = join(fx.base, "no-gh-bin");
  mkdirSync(emptyBin, { recursive: true });
  symlinkSync(gitBin, join(emptyBin, "git"));

  const missingGh = spawnSync(process.execPath, [BIN, "test"], {
    cwd: fx.repo,
    env: { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, PATH: emptyBin, HOME: fx.home, PDD_STATE_DIR: fx.state, PDD_RUNTIME_URL: "http://127.0.0.1:1" },
    encoding: "utf8",
    timeout: 15000,
  });
  assert.equal(missingGh.status, 5, `expected exit 5, got ${missingGh.status}\nstdout=${missingGh.stdout}\nstderr=${missingGh.stderr}`);
  assert.match(missingGh.stderr, /Install the GitHub CLI, then run gh auth login/);
  assert.doesNotMatch(`${missingGh.stdout}\n${missingGh.stderr}`, /interface-missing|lazy-interfaces/);

  // 2. Real subprocess with signed-out `gh` (`gh auth token` exits 1)
  const signedOutBin = join(fx.base, "signed-out-bin");
  mkdirSync(signedOutBin, { recursive: true });
  symlinkSync(gitBin, join(signedOutBin, "git"));
  const fakeGhBin = join(signedOutBin, "gh");
  writeFileSync(fakeGhBin, "#!/bin/sh\nexit 1\n");
  chmodSync(fakeGhBin, 0o755);

  const signedOut = spawnSync(process.execPath, [BIN, "test"], {
    cwd: fx.repo,
    env: { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, PATH: signedOutBin, HOME: fx.home, PDD_STATE_DIR: fx.state, PDD_RUNTIME_URL: "http://127.0.0.1:1" },
    encoding: "utf8",
    timeout: 15000,
  });
  assert.equal(signedOut.status, 5, `expected exit 5, got ${signedOut.status}\nstdout=${signedOut.stdout}\nstderr=${signedOut.stderr}`);
  assert.match(signedOut.stderr, /Run gh auth login/);
  assert.doesNotMatch(`${signedOut.stdout}\n${signedOut.stderr}`, /interface-missing|lazy-interfaces/);

  // 3. Offline `pdd lint --local` still succeeds with exit 0 when `gh` is missing
  const localLint = spawnSync(process.execPath, [BIN, "lint", "--local"], {
    cwd: fx.repo,
    env: { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, PATH: emptyBin, HOME: fx.home, PDD_STATE_DIR: fx.state },
    encoding: "utf8",
    timeout: 15000,
  });
  assert.equal(localLint.status, 0, `expected local lint exit 0\nstdout=${localLint.stdout}\nstderr=${localLint.stderr}`);

  // 4. `pdd test --json` without `gh` exits 5 and emits valid JSON on stdout
  const missingGhJson = spawnSync(process.execPath, [BIN, "test", "--json"], {
    cwd: fx.repo,
    env: { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, PATH: emptyBin, HOME: fx.home, PDD_STATE_DIR: fx.state, PDD_RUNTIME_URL: "http://127.0.0.1:1" },
    encoding: "utf8",
    timeout: 15000,
  });
  assert.equal(missingGhJson.status, 5, missingGhJson.stderr);
  assert.match(missingGhJson.stderr, /Install the GitHub CLI, then run gh auth login/);
  const jsonPayload = JSON.parse(missingGhJson.stdout.trim());
  assert.equal(jsonPayload.exit_code, 5);
  assert.deepEqual(jsonPayload.rows, []);
  assert.match(jsonPayload.message, /Install the GitHub CLI, then run gh auth login/);
});

test("#3743: pdd test falls back cleanly to private TMPDIR when HOME is read-only, reuses it on --read, and exits 2 when unwritable", async t => {
  const setup = harbor(t);
  const tmpFallbackBase = join(setup.sandbox, "sandbox-tmp");
  mkdirSync(tmpFallbackBase, { recursive: true });
  chmodSync(setup.home, 0o555);
  t.after(() => { try { chmodSync(setup.home, 0o755); } catch {} });

  const fake = await fakeRuntime(t, (entry, f) => f.normal(entry));
  const sandboxEnv = {
    HOME: setup.home,
    TMPDIR: tmpFallbackBase,
    PDD_RUNTIME_URL: fake.origin,
  };

  // 1. Read-only HOME with writable TMPDIR falls back cleanly (never exit 3 / internal error)
  const { ports: p1 } = portsFor({ ...sandboxEnv });
  const code1 = await runCheck({ cwd: setup.repo, words: [], options: {} }, p1);
  assert.equal(code1, 0, `expected check pass exit 0 (not exit 3 internal error): stdout=${p1.stdout.text}\nstderr=${p1.stderr.text}`);
  assert.match(p1.stderr.text, /is not writable.*using .*pdd-runtime-.*PDD_STATE_DIR/);
  assert.doesNotMatch(p1.stderr.text, /internal error|mkdir/);

  // 2. Subsequent `pdd test --read` inside same read-only HOME sandbox finds the batch in deterministic fallback dir
  const { ports: pRead } = portsFor({ ...sandboxEnv });
  const codeRead = await runCheck(
    { cwd: setup.repo, words: [], options: { "--read": true, "--json": true } },
    pRead,
  );
  assert.equal(codeRead, 0, `expected --read exit 0 from fallback dir: stdout=${pRead.stdout.text}\nstderr=${pRead.stderr.text}`);
  const readJson = JSON.parse(pRead.stdout.text.trim());
  assert.equal(readJson.rows[0].state, "passed");

  // 3. Symlink at deterministic TMPDIR path is refused (creates private mkdtemp fallback instead)
  const setupSym = harbor(t);
  const tmpSym = join(setupSym.sandbox, "sym-tmp");
  const decoyTarget = join(setupSym.sandbox, "decoy");
  mkdirSync(tmpSym, { recursive: true });
  mkdirSync(decoyTarget, { recursive: true });
  chmodSync(setupSym.home, 0o555);
  t.after(() => { try { chmodSync(setupSym.home, 0o755); } catch {} });
  const uidTag = typeof process.getuid === "function" ? String(process.getuid()) : "user";
  symlinkSync(decoyTarget, join(tmpSym, `pdd-runtime-${uidTag}`));

  const { ports: pSym } = portsFor({ HOME: setupSym.home, TMPDIR: tmpSym, PDD_RUNTIME_URL: fake.origin });
  const codeSym = await runCheck({ cwd: setupSym.repo, words: [], options: {} }, pSym);
  assert.equal(codeSym, 0, `expected symlink-safe fallback exit 0: stdout=${pSym.stdout.text}\nstderr=${pSym.stderr.text}`);
  assert.equal(existsSync(join(decoyTarget, "batches")), false, "must never write through pre-existing TMPDIR symlink");

  // 4. Explicit unwritable PDD_STATE_DIR fails cleanly with exit 2 and actionable message (never exit 3)
  const roStateParent = join(setup.sandbox, "ro-state");
  mkdirSync(roStateParent, { recursive: true });
  chmodSync(roStateParent, 0o555);
  t.after(() => { try { chmodSync(roStateParent, 0o755); } catch {} });

  const { ports: pRo } = portsFor({ PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: setup.home, PDD_STATE_DIR: join(roStateParent, "nested"), PDD_RUNTIME_URL: fake.origin });
  const codeRo = await runCheck({ cwd: setup.repo, words: [], options: {} }, pRo);
  assert.equal(codeRo, 2, `expected exit 2 for unwritable explicit PDD_STATE_DIR: stderr=${pRo.stderr.text}`);
  assert.match(pRo.stderr.text, /PDD_STATE_DIR/);
  assert.doesNotMatch(pRo.stderr.text, /internal error|pdd test --read/);

  // 5. Both HOME and TMPDIR read-only -> clean exit 2 with PDD_STATE_DIR guidance (never exit 3)
  const roTmp = join(setup.sandbox, "ro-tmp");
  mkdirSync(roTmp, { recursive: true });
  chmodSync(roTmp, 0o555);
  t.after(() => { try { chmodSync(roTmp, 0o755); } catch {} });
  const { ports: pBothRo } = portsFor({ HOME: setup.home, TMPDIR: roTmp, PDD_RUNTIME_URL: fake.origin });
  const codeBothRo = await runCheck({ cwd: setup.repo, words: [], options: {} }, pBothRo);
  assert.equal(codeBothRo, 2, `expected exit 2 when HOME and TMPDIR are read-only: stderr=${pBothRo.stderr.text}`);
  assert.match(pBothRo.stderr.text, /PDD_STATE_DIR/);
  assert.doesNotMatch(pBothRo.stderr.text, /internal error|pdd test --read/);
});

test("#3744: pdd test and --read --details --json expose offending fields from nested HTTP 400 error.details", async t => {
  const setup = harbor(t);
  const serverDetails = {
    fields: [
      { field: "steps[0].input.amount", message: "must be a positive number" },
      { field: "steps[0].operation", message: "unknown operation" },
    ],
  };

  const fake = await fakeRuntime(t, (entry, f) => {
    if (entry.method === "POST" && entry.command === "check") {
      return {
        status: 400,
        json: {
          error: {
            code: "invalid-request",
            message: "The request is invalid. Check the listed fields.",
            details: serverDetails,
          },
        },
      };
    }
    return f.normal(entry);
  });

  const runEnv = { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: setup.home, PDD_STATE_DIR: setup.state, PDD_RUNTIME_URL: fake.origin };
  const { ports: p1 } = portsFor(runEnv);
  const code = await runCheck({ cwd: setup.repo, words: [], options: {} }, p1);
  assert.equal(code, 4, `stdout=${p1.stdout.text}\nstderr=${p1.stderr.text}`);
  assert.match(p1.stdout.text, /invalid-request/);
  assert.match(p1.stdout.text, /steps\[0\]\.input\.amount/);
  assert.match(p1.stdout.text, /must be a positive number/);

  const { ports: pRead } = portsFor(runEnv);
  const readCode = await runCheck(
    { cwd: setup.repo, words: [], options: { "--read": true, "--details": true, "--json": true } },
    pRead,
  );
  assert.equal(readCode, 4, `stdout=${pRead.stdout.text}\nstderr=${pRead.stderr.text}`);
  const parsed = JSON.parse(pRead.stdout.text.trim());
  const refusal = parsed.rows[0].refusals[0];
  assert.equal(refusal.code, "invalid-request");
  assert.match(String(refusal.field), /steps\[0\]\.input\.amount/);
  assert.match(String(refusal.section), /steps\[0\]\.input\.amount/);
  assert.match(String(refusal.engine_message), /must be a positive number/);

  // Single-field object shape in error.details also surfaces field + engine_message
  const fakeSingle = await fakeRuntime(t, (entry, f) => {
    if (entry.method === "POST" && entry.command === "check") {
      return {
        status: 400,
        json: {
          error: {
            code: "invalid-request",
            message: "The request is invalid. Check the listed fields.",
            details: { field: "steps[0].input", reason: "unexpected key" },
          },
        },
      };
    }
    return f.normal(entry);
  });
  const setupSingle = harbor(t);
  const { ports: pSingle } = portsFor({ PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: setupSingle.home, PDD_STATE_DIR: setupSingle.state, PDD_RUNTIME_URL: fakeSingle.origin });
  const singleCode = await runCheck({ cwd: setupSingle.repo, words: [], options: { "--json": true } }, pSingle);
  assert.equal(singleCode, 4);
  const singleParsed = JSON.parse(pSingle.stdout.text.trim());
  assert.equal(singleParsed.rows[0].refusals[0].field, "steps[0].input");
  assert.match(String(singleParsed.rows[0].refusals[0].engine_message), /unexpected key/);
});

test("#3764: standalone PROMPT.md --cli works on plain CLI prompts, --no-open is accepted on direct runs, option errors name the option, and admitted-interface-unavailable names Story --cli + setupId", async t => {
  const fx = makeTempRepo(t, PLAIN_TEMPCONV_REPO);
  const setupUuid = "c7a9a4fb-21d5-4b14-96f2-96dbfa204f67";

  const fake = await fakeRuntime(t, (entry, f) => {
    if (entry.method === "GET" && entry.url.startsWith("/v1/capacity")) {
      return { status: 200, json: { features: ["lazy-interfaces"], engine_sha: "eae2202a68d00ab762fcbbf1eba0d8607a132a15" } };
    }
    if (entry.method === "POST" && entry.command === "lint") {
      return { status: 200, json: f.lint(entry.request.requestId, [{ path: "prompts/tempconv.prompt.md", state: "approved", admission_state: "approved" }]) };
    }
    if (entry.method === "POST" && entry.command === "try") {
      return { status: 200, json: f.tryJob(entry.request.requestId) };
    }
    if (entry.method === "GET" && entry.url.includes("/world")) {
      return { status: 200, json: { version: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa:1", world: {} } };
    }
    if (entry.method === "GET" && entry.url.endsWith("/model")) {
      return {
        status: 200,
        json: {
          usage: { calls: 1, cap: 400 },
          entries: [{
            entry_path: "prompts/tempconv.prompt.md",
            operation: "main",
            cli: true,
            input_schema: {
              type: "object",
              properties: { argv: { type: "array", items: { type: "string" } } },
              required: ["argv"],
              additionalProperties: false,
            },
          }],
        },
      };
    }
    return f.normal(entry);
  });

  fake.capacity = () => ({ status: 200, json: { features: ["lazy-interfaces"], engine_sha: "eae2202a68d00ab762fcbbf1eba0d8607a132a15" } });
  const env = { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: fx.home, PDD_STATE_DIR: fx.state, PDD_RUNTIME_URL: fake.origin };

  // 1. `pdd prompts/tempconv.prompt.md --cli` passes through to runtime-client runProgramTry -> openCli
  const { ports: cliPorts } = portsFor(env);
  const cliCode = await runTry(
    { cwd: fx.repo, words: ["prompts/tempconv.prompt.md"], options: { "--cli": true } },
    cliPorts,
  );
  assert.equal(cliCode, 0, `expected pdd PROMPT --cli exit 0: stdout=${cliPorts.stdout.text}\nstderr=${cliPorts.stderr.text}`);
  assert.match(cliPorts.stdout.text, /Try is ready: tempconv/);
  assert.equal(existsSync(join(fx.repo, ".pdd", "try", "bin", "tempconv")), true);

  // 2. `app-map.json --cli` still refuses with exit 2
  const { ports: mapPorts } = portsFor(env);
  const mapCode = await runTry(
    { cwd: fx.repo, words: ["app-map.json"], options: { "--cli": true } },
    mapPorts,
  );
  assert.equal(mapCode, 2);
  assert.match(mapPorts.stderr.text, /app-map\.json/);

  // 3. `pdd --no-open prompts/tempconv.prompt.md -- 100 C F` accepts `--no-open`
  //    and on admitted-interface-unavailable names `pdd tempconv --cli` and readable setupId!
  let tryPostSeen = false;
  const { ports: directPorts } = portsFor(env, {
    randomUUID: () => {
      // First two UUIDs are lint requests; third is the /v1/try setup request.
      if (!tryPostSeen && fake.posts.filter(p => p.command === "lint").length >= 3) {
        tryPostSeen = true;
        return setupUuid;
      }
      return `11111111-1111-4111-8111-${String(Math.floor(Math.random() * 1e12)).padStart(12, "0")}`;
    },
  });
  const directCode = await runTry(
    { cwd: fx.repo, words: ["prompts/tempconv.prompt.md", "100", "C", "F"], options: { "--no-open": true } },
    directPorts,
  );
  assert.equal(directCode, 125, `expected exit 125 (NOT exit 2 invalid option): stdout=${directPorts.stdout.text}\nstderr=${directPorts.stderr.text}`);
  assert.doesNotMatch(directPorts.stderr.text, /Invalid direct program option/);
  assert.match(directPorts.stderr.text, /admitted-interface-unavailable/);
  assert.match(directPorts.stderr.text, /pdd tempconv --cli/);
  assert.match(directPorts.stderr.text, /pdd prompts\/tempconv\.prompt\.md --cli/);
  assert.match(directPorts.stderr.text, /pdd test --read [0-9a-f-]{36}/);

  // 4. Unsupported option with trailing program args exits 2 and gives an option-specific Fix (not connection hint)
  const { ports: badOptPorts } = portsFor(env);
  const badOptCode = await runTry(
    { cwd: fx.repo, words: ["prompts/tempconv.prompt.md", "100", "C", "F"], options: { "--page": true } },
    badOptPorts,
  );
  assert.equal(badOptCode, 2, `stderr=${badOptPorts.stderr.text}`);
  assert.match(badOptPorts.stderr.text, /Invalid direct program option: --page/);
  assert.match(badOptPorts.stderr.text, /Fix:.*--page/);
  assert.doesNotMatch(badOptPorts.stderr.text, /Check the prompt, data and interpreter connection/);

  // 5. `pdd . --help` shows concise everyday help (with --no-open) and `pdd . --help --all` separates direct CLI prefix options from session options
  const helpRes = spawnSync(process.execPath, [BIN, ".", "--help"], {
    cwd: fx.repo,
    env: { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, PATH: process.env.PATH, HOME: fx.home, PDD_STATE_DIR: fx.state },
    encoding: "utf8",
    timeout: 15000,
  });
  assert.equal(helpRes.status, 0, helpRes.stderr);
  assert.match(helpRes.stdout, /--no-open/);
  assert.match(helpRes.stdout, /pdd \. --help --all/);

  const helpAllRes = spawnSync(process.execPath, [BIN, ".", "--help", "--all"], {
    cwd: fx.repo,
    env: { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, PATH: process.env.PATH, HOME: fx.home, PDD_STATE_DIR: fx.state },
    encoding: "utf8",
    timeout: 15000,
  });
  assert.equal(helpAllRes.status, 0, helpAllRes.stderr);
  assert.match(helpAllRes.stdout, /Direct CLI prefix options:[\s\S]*--no-open/);
});
