//! End-to-end regression tests for `#4347` default real local execution + `--mock` mode:
//! - P1-1: `needs` without `Live-local` clauses, Story-scoped gating, `pdd prove --sandbox vm` no-clause exit 3
//! - P1-2: `pdd test` always runs hosted Story checks (failing Story + passing `verify.checks` -> exit 1)
//! - P1-3: Full passing default `pdd test` saves `.pdd/records/` `prompt` verification record
//! - P1-4: `pdd .` and `pdd . --page` resolve root UI prompt identically with or without `--mock`
//! - P1-5: `--cache-clear` and `--fresh` normalized identically
//! - P1-6: Table-driven audit of `--single-request` and every read-only/diagnostic/narrowed flag
//! - P1-7: Default local `pdd test --json` extends hosted Check JSON envelope (one JSON doc, keeps `batch_id`/`rows`)
//! - P1-8: Selection-aware `--mock` proof reporting in plain text, `--json`, and direct mocked Try
//! - P1-9: `pdd prove --mock --trust-worktree` exits 2 on syntactically valid JSON with invalid live decl
//! - P1-10: Real non-TTY open stdin pipe (NO `PDD_LIVE_LOCAL_INTERACTIVE` override) + `CI` + `--json` prompt suppression
//! - P2-1 & P2-2: Positive `--mock` without `--files`, `--mock` conflict with `--jit`/`--target`/`--blind-build`,
//!   and `pdd prompts/app.prompt.md --mock` passthrough.

use pdd_cli::parser::{parse_argv, OptionValue};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

fn git_ok(root: &Path, args: &[&str]) {
    let status = Command::new("git")
        .current_dir(root)
        .args(args)
        .status()
        .unwrap();
    assert!(
        status.success(),
        "git {args:?} failed in {}",
        root.display()
    );
}

fn init_git(root: &Path) {
    fs::create_dir_all(root).unwrap();
    git_ok(root, &["init", "-q", "-b", "main"]);
    git_ok(root, &["config", "user.name", "Test User"]);
    git_ok(root, &["config", "user.email", "test@example.com"]);
}

fn commit_all(root: &Path, msg: &str) {
    git_ok(root, &["add", "."]);
    git_ok(root, &["commit", "-qm", msg]);
}

/// Write a deterministic fake `@promptdriven/runtime-client` that records invocations and
/// returns realistic hosted Check / Try JSON and plain-text outputs without any network call.
fn write_fake_runtime_client(dir: &Path, log_file: &Path) {
    fs::create_dir_all(dir.join("src/runtime")).unwrap();
    fs::write(
        dir.join("package.json"),
        r#"{"name":"@promptdriven/runtime-client","version":"2.2.0","type":"module","main":"src/index.mjs"}"#,
    )
    .unwrap();
    let log_json = serde_json::to_string(&log_file.to_string_lossy().to_string()).unwrap();
    let script = format!(
        r#"import {{ appendFileSync }} from 'node:fs';

const LOG = {log_json};

function record(entry) {{
  appendFileSync(LOG, JSON.stringify(entry) + '\n');
}}

export async function runCheck(args, ports = {{}}) {{
  const words = args?.words || [];
  const options = args?.options || {{}};
  const mode = process.env.FAKE_CHECK_MODE || 'pass';
  const isJson = Boolean(options['--json']);
  const failStory = process.env.FAKE_FAIL_STORY || '';
  const shouldFail = mode === 'fail' || (failStory && words.some(w => w.includes(failStory)));
  const testPath = process.env.FAKE_TEST_PATH || (words.length ? `tests/${{words[0].replace(/^.*\//, '').replace(/\.(md|json)$/, '')}}.json` : 'tests/my-app.json');
  const exitCode = shouldFail ? 1 : 0;
  record({{ kind: 'check', words, options, exitCode }});

  const payload = {{
    batch_id: '20261224-040000-fake',
    exit_code: exitCode,
    ok: !shouldFail,
    summary_line: shouldFail ? '1 failed.' : '1 passed.',
    calls_used: 2,
    rows: [{{
      test: testPath,
      state: shouldFail ? 'failed' : 'passed',
      checks: {{ passed: shouldFail ? 0 : 1, total: 1 }},
      calls_used: 2,
    }}],
  }};

  if (typeof ports.exitCodeFor === 'function') {{
    ports.exitCodeFor(payload.rows, options, {{
      outcomeOverall: () => ({{ overall: shouldFail ? 'failed' : 'passed' }}),
    }});
  }}
  const out = ports.stdout || process.stdout;
  if (isJson) {{
    out.write(JSON.stringify(payload) + '\n');
  }} else {{
    out.write(shouldFail ? 'Story failed.\n' : 'Story passed.\n');
  }}
  return exitCode;
}}
runCheck.supportsSingleRequest = true;

export async function runTry(args, ports = {{}}) {{
  const words = args?.words || [];
  const options = args?.options || {{}};
  record({{ kind: 'try', words, options }});
  const out = ports.stdout || process.stdout;
  out.write(`Try opened: ${{words.join(' ') || '.'}}\n`);
  return 0;
}}

export async function runRequest() {{ return 0; }}
export async function runJobs() {{ return 0; }}
export async function readSavedStoryEvidence() {{ return {{ stories: [], warnings: [] }}; }}
"#
    );
    fs::write(dir.join("src/runtime/index.mjs"), script).unwrap();
    fs::write(
        dir.join("src/index.mjs"),
        "export * from './runtime/index.mjs';\n",
    )
    .unwrap();
}

fn add_story(repo: &Path, slug: &str, prompt_stem: &str, with_port: bool) {
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(repo.join("user_stories")).unwrap();
    fs::create_dir_all(repo.join("tests")).unwrap();
    let ext_section = if with_port {
        "\n## External ports\n\n- `git.branch()`\n"
    } else {
        ""
    };
    fs::write(
        repo.join(format!("prompts/{prompt_stem}.prompt.md")),
        format!("# {prompt_stem}\n\n## Entry\n\n- `run({{}})` -> `{{ ok: bool }}`\n{ext_section}"),
    )
    .unwrap();
    fs::write(
        repo.join(format!("user_stories/{slug}.md")),
        format!("# {slug}\n\n## Acceptance criteria\n\n1. **ok** Returns ok.\n"),
    )
    .unwrap();
    fs::write(
        repo.join(format!("tests/{slug}.json")),
        format!(
            r#"{{"entry_path":"prompts/{prompt_stem}.prompt.md","initial_world":{{}},"simulation":{{}},"steps":[{{"id":"s1","op":"run","input":{{}},"checks":{{"ok":[["result","/ok","=",true]]}}}}]}}"#
        ),
    )
    .unwrap();
}

fn run_pdd(
    repo: &Path,
    home: &Path,
    state: &Path,
    fake_client: Option<&Path>,
    args: &[&str],
    extra_env: &[(&str, &str)],
) -> (i32, String, String) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
    cmd.args(args)
        .current_dir(repo)
        .env("HOME", home)
        .env("PDD_STATE_DIR", state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")
        .env("PDD_RUNTIME_CLIENT_NO_BG_REFRESH", "1")
        .env_remove("CI")
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .env_remove("PDD_LIVE_LOCAL_INTERACTIVE")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(client) = fake_client {
        cmd.env("PDD_RUNTIME_CLIENT_PATH", client);
    }
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    let out = cmd.output().unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn read_log(log_file: &Path) -> Vec<Value> {
    let Ok(text) = fs::read_to_string(log_file) else {
        return Vec::new();
    };
    text.lines()
        .filter(|l| !l.trim().is_empty())
        .filter_map(|l| serde_json::from_str::<Value>(l).ok())
        .collect()
}

fn approve_repo(repo: &Path, state: &Path) {
    let mut env = BTreeMap::new();
    env.insert("PDD_STATE_DIR".to_string(), state.display().to_string());
    pdd_core::live_local::save_repo_approval(
        &pdd_core::live_local::canonical_repo_identity(repo),
        &env,
    )
    .unwrap();
}

#[test]
fn p1_1_needs_only_story_scoped_gating_and_prove_explicit_no_clauses() {
    let _slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let fake_client = tmp.path().join("fake-client");
    let log_file = tmp.path().join("calls.jsonl");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    write_fake_runtime_client(&fake_client, &log_file);

    // 1. Repo with `needs` WITHOUT `proof_clauses`: default execution activates live-local
    //    across `pdd test`, `pdd .` / `pdd <STORY>`, and `pdd prove`, while preserving `--mock`.
    let needs_only = tmp.path().join("needs-only");
    init_git(&needs_only);
    fs::write(
        needs_only.join("pdd.json"),
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "verify": {"checks": [{"id": "unit", "when": ["**"], "run": "true"}]}
}"#,
    )
    .unwrap();
    add_story(&needs_only, "my-app", "app", false);
    fs::write(needs_only.join("app.txt"), "v1\n").unwrap();
    commit_all(&needs_only, "init");
    fs::write(needs_only.join("app.txt"), "v2\n").unwrap();

    // 1a. Unapproved `pdd test my-app` and `pdd test` enter default live-local (exit 3).
    let (c_test_unapp, o_test_unapp, e_test_unapp) = run_pdd(
        &needs_only,
        &home,
        &state,
        Some(&fake_client),
        &["test", "my-app"],
        &[],
    );
    assert_eq!(
        c_test_unapp, 3,
        "needs-only unapproved pdd test must activate default live-local: {o_test_unapp}{e_test_unapp}"
    );
    assert!(
        e_test_unapp.contains("Local proof is not ready. Run pdd doctor, or pass --mock"),
        "{e_test_unapp}"
    );

    // 1b. `pdd test my-app --mock` and `--mock --json` opt out cleanly with honest Simulated report + hint.
    let (c_mock_plain, o_mock_plain, e_mock_plain) = run_pdd(
        &needs_only,
        &home,
        &state,
        Some(&fake_client),
        &["test", "my-app", "--mock"],
        &[],
    );
    assert_eq!(c_mock_plain, 0, "{o_mock_plain}{e_mock_plain}");
    assert!(
        o_mock_plain.contains("Run pdd test for local proof."),
        "{o_mock_plain}"
    );

    let (c_mock_json, o_mock_json, e_mock_json) = run_pdd(
        &needs_only,
        &home,
        &state,
        Some(&fake_client),
        &["test", "my-app", "--mock", "--json"],
        &[],
    );
    assert_eq!(c_mock_json, 0, "{o_mock_json}{e_mock_json}");
    let jm: Value = serde_json::from_str(o_mock_json.trim()).expect("valid JSON");
    assert_eq!(jm["live_local"]["outcome"], "Simulated");
    assert_eq!(
        jm["live_local"]["coverage"]["live-local"]["status"],
        "Simulated"
    );
    assert_eq!(jm["live_local"]["hint"], "Run pdd test for local proof.");

    // 1c. `pdd my-app` and `pdd .` activate live-local gate (non-TTY auto-fallback emits note + hint),
    //     while `pdd my-app --mock` bypasses live-local gate and emits hint without fallback note.
    for argv in [&["my-app"][..], &["."][..]] {
        let (c_try, o_try, e_try) =
            run_pdd(&needs_only, &home, &state, Some(&fake_client), argv, &[]);
        assert_eq!(c_try, 0, "{argv:?}: stdout={o_try} stderr={e_try}");
        assert!(
            e_try.contains("Note: running mocked Prompt Space session"),
            "{argv:?} must hit live-local auto-try gate: stderr={e_try}"
        );
        assert!(
            o_try.contains("Run pdd test for local proof."),
            "{argv:?} must emit local proof hint: stdout={o_try}"
        );
    }
    let (c_try_mock, o_try_mock, e_try_mock) = run_pdd(
        &needs_only,
        &home,
        &state,
        Some(&fake_client),
        &["my-app", "--mock"],
        &[],
    );
    assert_eq!(c_try_mock, 0, "{o_try_mock}{e_try_mock}");
    assert!(
        !e_try_mock.contains("Note: running mocked Prompt Space session"),
        "{e_try_mock}"
    );
    assert!(
        o_try_mock.contains("Run pdd test for local proof."),
        "{o_try_mock}"
    );

    // 1d. Unapproved `pdd prove --focused` activates live-local stage (exit 3, Not proved).
    let (c_prove_unapp, o_prove_unapp, e_prove_unapp) = run_pdd(
        &needs_only,
        &home,
        &state,
        None,
        &["prove", "--focused"],
        &[],
    );
    assert_eq!(
        c_prove_unapp, 3,
        "needs-only unapproved pdd prove must exit 3: {o_prove_unapp}{e_prove_unapp}"
    );
    assert!(
        e_prove_unapp.contains("Local proof is not ready. Run pdd doctor, or pass --mock"),
        "{e_prove_unapp}"
    );

    // 1e. Once approved: `pdd test my-app --json` AND `pdd prove --focused --json` BOTH run live
    //     inside the throwaway sandbox and return `Proved` (exit 0), while `pdd prove --focused --mock --json`
    //     fails closed with exit 3 and `[mock-mode]`.
    approve_repo(&needs_only, &state);
    let (c_test_live, o_test_live, e_test_live) = run_pdd(
        &needs_only,
        &home,
        &state,
        Some(&fake_client),
        &["test", "my-app", "--json"],
        &[],
    );
    assert_eq!(
        c_test_live, 0,
        "approved needs-only pdd test must run live and pass: stdout={o_test_live} stderr={e_test_live}"
    );
    let jtl: Value = serde_json::from_str(o_test_live.trim()).expect("valid JSON");
    assert_eq!(jtl["live_local"]["outcome"], "Proved");
    assert_eq!(
        jtl["live_local"]["coverage"]["live-local"]["status"],
        "Live-local"
    );

    let (c_prove_live, o_prove_live, e_prove_live) = run_pdd(
        &needs_only,
        &home,
        &state,
        None,
        &["prove", "--focused", "--json"],
        &[],
    );
    assert_eq!(
        c_prove_live, 0,
        "approved needs-only pdd prove must run live and pass: stdout={o_prove_live} stderr={e_prove_live}"
    );
    let jpl: Value = serde_json::from_str(o_prove_live.trim()).expect("valid JSON");
    assert_eq!(jpl["outcome"], "Proved");
    assert_eq!(jpl["live_local"]["outcome"], "Proved");
    assert_eq!(
        jpl["live_local"]["coverage"]["live-local"]["status"],
        "Live-local"
    );

    let (c_prove_mock, o_prove_mock, e_prove_mock) = run_pdd(
        &needs_only,
        &home,
        &state,
        None,
        &["prove", "--focused", "--mock", "--json"],
        &[],
    );
    assert_eq!(
        c_prove_mock, 3,
        "needs-only pdd prove --mock must fail closed with exit 3: stdout={o_prove_mock} stderr={e_prove_mock}"
    );
    let jpm: Value = serde_json::from_str(o_prove_mock.trim()).expect("valid JSON");
    assert_eq!(jpm["outcome"], "Not proved");
    assert_eq!(jpm["live_local"]["outcome"], "Not proved");
    assert_eq!(
        jpm["live_local"]["reasons"]["live-local"],
        "Skipped local proof (--mock)."
    );
    assert!(jpm["notProvedReasons"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r.as_str().unwrap_or("").contains("[mock-mode]")));

    // 2. Repo with `needs` AND explicit Simulated-only `proof_clauses` (zero Live-local clauses):
    //    plain `pdd test` and `pdd prove` stay ordinary (exit 0), while explicit `pdd prove --sandbox vm` exits 3.
    let sim_only = tmp.path().join("sim-only");
    init_git(&sim_only);
    fs::write(
        sim_only.join("pdd.json"),
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {"unit": {"parts": ["app"], "level": "Simulated", "needs": []}},
  "verify": {"checks": [{"id": "unit", "when": ["**"], "run": "true"}]}
}"#,
    )
    .unwrap();
    add_story(&sim_only, "my-app", "app", false);
    fs::write(sim_only.join("app.txt"), "v1\n").unwrap();
    commit_all(&sim_only, "init sim-only");
    fs::write(sim_only.join("app.txt"), "v2\n").unwrap();

    let (c_sim_test, o_sim_test, e_sim_test) = run_pdd(
        &sim_only,
        &home,
        &state,
        Some(&fake_client),
        &["test", "my-app"],
        &[],
    );
    assert_eq!(
        c_sim_test, 0,
        "explicit Simulated-only pdd test must stay ordinary: {o_sim_test}{e_sim_test}"
    );
    assert!(
        !e_sim_test.contains("Local proof is not ready"),
        "{e_sim_test}"
    );

    let (c_sim_prove, o_sim_prove, e_sim_prove) =
        run_pdd(&sim_only, &home, &state, None, &["prove", "--focused"], &[]);
    assert_eq!(
        c_sim_prove, 0,
        "explicit Simulated-only pdd prove must stay ordinary: {o_sim_prove}{e_sim_prove}"
    );

    let (c_sim_vm, o_sim_vm, e_sim_vm) = run_pdd(
        &sim_only,
        &home,
        &state,
        None,
        &["prove", "--focused", "--sandbox", "vm"],
        &[],
    );
    assert_eq!(
        c_sim_vm, 3,
        "explicit `pdd prove --sandbox vm` with zero live clauses must exit 3: {o_sim_vm}{e_sim_vm}"
    );

    // 3. Plain repo with NEITHER `needs` NOR `proof_clauses` stays completely ordinary.
    let plain = tmp.path().join("plain");
    init_git(&plain);
    fs::write(
        plain.join("pdd.json"),
        r#"{"verify": {"checks": [{"id": "unit", "when": ["**"], "run": "true"}]}}"#,
    )
    .unwrap();
    add_story(&plain, "my-app", "app", false);
    fs::write(plain.join("app.txt"), "v1\n").unwrap();
    commit_all(&plain, "init plain");
    fs::write(plain.join("app.txt"), "v2\n").unwrap();

    let (c_plain_test, o_plain_test, e_plain_test) = run_pdd(
        &plain,
        &home,
        &state,
        Some(&fake_client),
        &["test", "my-app"],
        &[],
    );
    assert_eq!(c_plain_test, 0, "{o_plain_test}{e_plain_test}");
    assert!(
        !e_plain_test.contains("Local proof is not ready"),
        "{e_plain_test}"
    );
    let (c_plain_prove, o_plain_prove, e_plain_prove) =
        run_pdd(&plain, &home, &state, None, &["prove", "--focused"], &[]);
    assert_eq!(c_plain_prove, 0, "{o_plain_prove}{e_plain_prove}");

    // 4. Pure Prompt Space `needs`-only repo (zero `verify.checks`): Story declaring external port
    //    activates live-local by default (unapproved -> exit 3; --mock -> exit 0 + hint), while
    //    unrelated pure in-memory sibling Story stays ordinary.
    let pure_ps = tmp.path().join("pure-prompt-space-needs");
    init_git(&pure_ps);
    fs::write(
        pure_ps.join("pdd.json"),
        r#"{"needs": {"git": {"kind": "tool", "binary": "git"}}}"#,
    )
    .unwrap();
    add_story(&pure_ps, "health", "health", true);
    add_story(&pure_ps, "about", "about", false);
    commit_all(&pure_ps, "init pure prompt space needs");

    let (c_ps_live, o_ps_live, e_ps_live) = run_pdd(
        &pure_ps,
        &home,
        &state,
        Some(&fake_client),
        &["test", "health"],
        &[],
    );
    assert_eq!(
        c_ps_live, 3,
        "pure Prompt Space needs-only Story with external port must activate default live-local: {o_ps_live}{e_ps_live}"
    );
    assert!(
        e_ps_live.contains("Local proof is not ready. Run pdd doctor, or pass --mock"),
        "{e_ps_live}"
    );
    let (c_ps_mock, o_ps_mock, e_ps_mock) = run_pdd(
        &pure_ps,
        &home,
        &state,
        Some(&fake_client),
        &["test", "health", "--mock"],
        &[],
    );
    assert_eq!(c_ps_mock, 0, "{o_ps_mock}{e_ps_mock}");
    assert!(
        o_ps_mock.contains("Run pdd test for local proof."),
        "{o_ps_mock}"
    );
    let (c_ps_about, o_ps_about, e_ps_about) = run_pdd(
        &pure_ps,
        &home,
        &state,
        Some(&fake_client),
        &["test", "about"],
        &[],
    );
    assert_eq!(
        c_ps_about, 0,
        "zero-port sibling Story in multi-Story pure Prompt Space repo must stay ordinary: {o_ps_about}{e_ps_about}"
    );

    // 5. Repo with explicit live clauses `checkout` and `notify`:
    //    - `pdd test my-app` (unrelated Story) runs ordinary hosted check (exit 0) even when unapproved!
    //    - `pdd test checkout` enters local proof (unapproved -> exit 3)!
    let scoped = tmp.path().join("scoped");
    init_git(&scoped);
    fs::write(
        scoped.join("pdd.json"),
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {
    "checkout": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]},
    "notify": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]}
  },
  "verify": {"checks": [{"id": "checkout", "when": ["**"], "run": "true"}]}
}"#,
    )
    .unwrap();
    add_story(&scoped, "my-app", "app", false);
    add_story(&scoped, "checkout", "checkout", false);
    commit_all(&scoped, "init scoped");

    let (c_unrel, o_unrel, e_unrel) = run_pdd(
        &scoped,
        &home,
        &state,
        Some(&fake_client),
        &["test", "my-app"],
        &[],
    );
    assert_eq!(
        c_unrel, 0,
        "unrelated Story must run ordinary check without entering local proof: {o_unrel}{e_unrel}"
    );
    assert!(!e_unrel.contains("Local proof is not ready"), "{e_unrel}");

    let (c_checkout, o_checkout, e_checkout) = run_pdd(
        &scoped,
        &home,
        &state,
        Some(&fake_client),
        &["test", "checkout"],
        &[],
    );
    assert_eq!(
        c_checkout, 3,
        "matching live clause Story must enter local proof (unapproved -> 3): {o_checkout}{e_checkout}"
    );
    assert!(
        e_checkout.contains("Local proof is not ready. Run pdd doctor, or pass --mock"),
        "{e_checkout}"
    );
}

#[test]
fn p1_2_p1_3_p1_7_hosted_story_check_records_and_json_envelope_merge() {
    let _slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let fake_client = tmp.path().join("fake-client");
    let log_file = tmp.path().join("calls.jsonl");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    write_fake_runtime_client(&fake_client, &log_file);

    let repo = tmp.path().join("mixed");
    init_git(&repo);
    fs::write(
        repo.join("pdd.json"),
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {
    "check": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]}
  },
  "verify": {"checks": [{"id": "check", "when": ["**"], "run": "true"}]}
}"#,
    )
    .unwrap();
    add_story(&repo, "my-app", "app", false);
    commit_all(&repo, "init mixed");
    approve_repo(&repo, &state);

    // 1. P1-2: Failing Story + passing verify.checks MUST exit 1 (NEVER Proved / exit 0) and write NO record!
    let (c_fail, o_fail, e_fail) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "my-app", "--json"],
        &[
            ("FAKE_CHECK_MODE", "fail"),
            ("FAKE_TEST_PATH", "tests/my-app.json"),
        ],
    );
    assert_eq!(
        c_fail, 1,
        "failing Story + passing verify.checks MUST exit 1: stdout={o_fail} stderr={e_fail}"
    );
    let jf: Value = serde_json::from_str(o_fail.trim()).expect("single valid JSON doc on failure");
    assert_eq!(jf["exit_code"], 1);
    assert_eq!(jf["batch_id"], "20261224-040000-fake");
    assert_eq!(jf["rows"][0]["state"], "failed");
    assert_eq!(jf["live_local"]["outcome"], "Failed");
    assert!(
        !repo.join(".pdd/records/prompts/app.json").exists(),
        "failing run must not save prompt verification record"
    );

    // 2. P1-3 + P1-7: Full passing default `pdd test --json` merges hosted Check JSON + `live_local`
    //    AND saves `.pdd/records/prompts/app.json`!
    let (c_pass, o_pass, e_pass) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "--json"],
        &[
            ("FAKE_CHECK_MODE", "pass"),
            ("FAKE_TEST_PATH", "tests/my-app.json"),
        ],
    );
    assert_eq!(
        c_pass, 0,
        "passing default local test must exit 0: {o_pass}{e_pass}"
    );
    let jp: Value = serde_json::from_str(o_pass.trim()).expect("single valid JSON doc on pass");
    assert_eq!(jp["exit_code"], 0);
    assert_eq!(jp["ok"], true);
    assert_eq!(jp["batch_id"], "20261224-040000-fake");
    assert_eq!(jp["summary_line"], "1 passed.");
    assert_eq!(jp["rows"][0]["state"], "passed");
    assert_eq!(jp["live_local"]["outcome"], "Proved");
    assert_eq!(
        jp["live_local"]["coverage"]["check"]["status"],
        "Live-local"
    );

    let rec_path = repo.join(".pdd/records/prompts/app.json");
    assert!(
        rec_path.is_file(),
        "full passing default pdd test in repo with live clauses must save prompt verification record"
    );
    let rec_json: Value = serde_json::from_str(&fs::read_to_string(&rec_path).unwrap()).unwrap();
    assert_eq!(
        rec_json["prompt_verification"]["verification_scope"],
        "prompt"
    );
}

#[test]
fn p1_4_dot_and_dot_page_open_root_ui_prompt_identically_with_or_without_mock() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let fake_client = tmp.path().join("fake-client");
    let log_file = tmp.path().join("calls.jsonl");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    write_fake_runtime_client(&fake_client, &log_file);

    let repo = tmp.path().join("ui-repo");
    init_git(&repo);
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::write(
        repo.join("pdd.json"),
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {
    "check": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]}
  }
}"#,
    )
    .unwrap();
    fs::write(
        repo.join("prompts/dashboard.prompt.md"),
        "---\nkind: screen\n---\n# Dashboard\n\n## Appearance\n\n![Dashboard](dashboard.ui.svg)\n\n## Entry\n\n- `render({ state })` -> `{ html, state }`\n",
    )
    .unwrap();
    commit_all(&repo, "init root ui without stories");

    for argv in [
        &["."][..],
        &[".", "--mock"],
        &[".", "--page"],
        &[".", "--page", "--mock"],
    ] {
        let (code, stdout, stderr) = run_pdd(&repo, &home, &state, Some(&fake_client), argv, &[]);
        assert_eq!(code, 0, "{argv:?}: stdout={stdout} stderr={stderr}");
        assert!(
            stdout.contains("prompts/dashboard.prompt.md"),
            "{argv:?} must select root UI prompt: stdout={stdout} stderr={stderr}"
        );
    }

    // Explicit local-proof flag on a Story-less repo remains guarded (exit 2).
    let (c_exp, _, e_exp) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &[".", "--sandbox", "os"],
        &[],
    );
    assert_eq!(
        c_exp, 2,
        "explicit local-proof flag on Story-less repo must stay guarded: {e_exp}"
    );
}

#[test]
fn p1_5_cache_clear_and_fresh_select_identical_execution_mode() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let fake_client = tmp.path().join("fake-client");
    let log_file = tmp.path().join("calls.jsonl");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    write_fake_runtime_client(&fake_client, &log_file);

    let repo = tmp.path().join("cache-repo");
    init_git(&repo);
    fs::write(
        repo.join("pdd.json"),
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {
    "check": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]}
  }
}"#,
    )
    .unwrap();
    add_story(&repo, "my-app", "app", false);
    commit_all(&repo, "init");

    // Both `--cache-clear` and `--fresh` enter default local proof (unapproved -> exit 3, NOT exit 2!).
    let (c_cc, _, e_cc) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "my-app", "--cache-clear"],
        &[],
    );
    let (c_fr, _, e_fr) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "my-app", "--fresh"],
        &[],
    );
    assert_eq!(c_cc, 3, "cache-clear stderr={e_cc}");
    assert_eq!(c_fr, 3, "fresh stderr={e_fr}");
    assert_eq!(e_cc, e_fr);

    // Both compatible with `--sandbox os` (unapproved -> exit 3, NOT exit 2!).
    let (c_cc_sb, _, e_cc_sb) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "my-app", "--cache-clear", "--sandbox", "os"],
        &[],
    );
    let (c_fr_sb, _, e_fr_sb) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "my-app", "--fresh", "--sandbox", "os"],
        &[],
    );
    assert_eq!(c_cc_sb, 3, "cache-clear+sandbox stderr={e_cc_sb}");
    assert_eq!(c_fr_sb, 3, "fresh+sandbox stderr={e_fr_sb}");

    // Both compatible with `--mock` (bypass local gate -> exit 0).
    let (c_cc_m, _, e_cc_m) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "my-app", "--cache-clear", "--mock"],
        &[],
    );
    let (c_fr_m, _, e_fr_m) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "my-app", "--fresh", "--mock"],
        &[],
    );
    assert_eq!(c_cc_m, 0, "cache-clear+mock stderr={e_cc_m}");
    assert_eq!(c_fr_m, 0, "fresh+mock stderr={e_fr_m}");
}

#[test]
fn p1_6_table_driven_diagnostic_and_narrowed_flags_never_start_local_proof() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let fake_client = tmp.path().join("fake-client");
    let log_file = tmp.path().join("calls.jsonl");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    write_fake_runtime_client(&fake_client, &log_file);

    let repo = tmp.path().join("diag-repo");
    init_git(&repo);
    fs::write(
        repo.join("pdd.json"),
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {
    "check": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]}
  }
}"#,
    )
    .unwrap();
    add_story(&repo, "my-app", "app", false);
    commit_all(&repo, "init");

    // 1. Every diagnostic / narrowed / alternate flag must NOT trigger automatic local proof
    //    (must NOT emit "Local proof is not ready" / exit 3 from local approval gate).
    let auto_excluded: &[&[&str]] = &[
        &["test", "my-app", "--single-request"],
        &["test", "--retry", "20261224-040000-fake"],
        &["test", "--reconcile", "20261224-040000-fake"],
        &["test", "--reconcile-stale"],
        &["test", "my-app", "--explain-bindings"],
        &["test", "--request", "11111111-1111-4111-8111-111111111111"],
        &["test", "my-app", "--lf"],
        &["test", "--journeys"],
        &[
            "test",
            "--screen",
            "http://127.0.0.1:9",
            "--drawing",
            "missing.ui.svg",
        ],
        &["test", "--affected", "--files"],
        &["test", "my-app", "--step", "s1"],
        &["test", "tests/my-app.json", "--scenario-only"],
        &["test", "my-app", "--jit", "--offline"],
        &["my-app", "--serve", "0"],
    ];
    for argv in auto_excluded {
        let (code, _out, err) = run_pdd(&repo, &home, &state, Some(&fake_client), argv, &[]);
        assert!(
            !err.contains("Local proof is not ready"),
            "{argv:?} unexpectedly entered local proof (code={code}): {err}"
        );
    }

    // 2. Every diagnostic / narrowed / alternate flag combined with explicit `--sandbox os` MUST exit 2!
    let explicit_conflicts: &[&[&str]] = &[
        &["test", "my-app", "--single-request", "--sandbox", "os"],
        &["test", "--retry", "20261224-040000-fake", "--sandbox", "os"],
        &[
            "test",
            "--reconcile",
            "20261224-040000-fake",
            "--sandbox",
            "os",
        ],
        &["test", "--reconcile-stale", "--sandbox", "os"],
        &["test", "my-app", "--explain-bindings", "--sandbox", "os"],
        &[
            "test",
            "--request",
            "11111111-1111-4111-8111-111111111111",
            "--sandbox",
            "os",
        ],
        &["test", "my-app", "--lf", "--sandbox", "os"],
        &["test", "--journeys", "--sandbox", "os"],
        &[
            "test",
            "--screen",
            "http://127.0.0.1:9",
            "--drawing",
            "missing.ui.svg",
            "--sandbox",
            "os",
        ],
        &["test", "--affected", "--sandbox", "os"],
        &["test", "my-app", "--step", "s1", "--sandbox", "os"],
        &[
            "test",
            "tests/my-app.json",
            "--scenario-only",
            "--sandbox",
            "os",
        ],
        &["test", "my-app", "--jit", "--sandbox", "os"],
        &["my-app", "--serve", "0", "--sandbox", "os"],
    ];
    for argv in explicit_conflicts {
        let (code, _out, err) = run_pdd(&repo, &home, &state, Some(&fake_client), argv, &[]);
        assert_eq!(
            code, 2,
            "{argv:?} must reject explicit local proof with exit 2: {err}"
        );
    }
}

#[test]
fn p1_8_and_p2_1_selection_aware_mock_reporting_plain_json_and_try() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let fake_client = tmp.path().join("fake-client");
    let log_file = tmp.path().join("calls.jsonl");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    write_fake_runtime_client(&fake_client, &log_file);

    // Unapproved repo with `checkout` (Live-local) and `display` (Simulated).
    let repo = tmp.path().join("mock-repo");
    init_git(&repo);
    fs::write(
        repo.join("pdd.json"),
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {
    "checkout": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]},
    "display": {"parts": ["app"], "level": "Simulated"}
  }
}"#,
    )
    .unwrap();
    add_story(&repo, "checkout", "checkout", false);
    add_story(&repo, "display", "display", false);
    commit_all(&repo, "init mock repo");

    // 1. P2-1 + P1-8: `pdd test checkout --mock` (NO `--files`!) bypasses sandbox/approval and emits hint.
    let (c_plain, o_plain, e_plain) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "checkout", "--mock"],
        &[],
    );
    assert_eq!(c_plain, 0, "{o_plain}{e_plain}");
    assert!(
        o_plain.contains("Run pdd test for local proof."),
        "{o_plain}"
    );

    // 2. P1-8: `pdd test checkout --mock --json` includes BOTH hosted Check fields AND `live_local` Simulated report + hint!
    let (c_json, o_json, e_json) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "checkout", "--mock", "--json"],
        &[],
    );
    assert_eq!(c_json, 0, "{o_json}{e_json}");
    let j: Value = serde_json::from_str(o_json.trim()).expect("valid JSON");
    assert_eq!(j["batch_id"], "20261224-040000-fake");
    assert_eq!(j["live_local"]["outcome"], "Simulated");
    assert_eq!(
        j["live_local"]["coverage"]["checkout"]["status"],
        "Simulated"
    );
    assert_eq!(j["live_local"]["hint"], "Run pdd test for local proof.");
    assert!(j["live_local"]["coverage"].get("display").is_none());

    // 3. P1-8: `pdd test display --mock` (unrelated Simulated-only Story) suppresses false hint in plain AND JSON!
    let (c_dp, o_dp, e_dp) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "display", "--mock"],
        &[],
    );
    assert_eq!(c_dp, 0, "{o_dp}{e_dp}");
    assert!(
        !o_dp.contains("Run pdd test for local proof."),
        "unrelated Story must not print false hint: {o_dp}"
    );
    let (c_dj, o_dj, e_dj) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "display", "--mock", "--json"],
        &[],
    );
    assert_eq!(c_dj, 0, "{o_dj}{e_dj}");
    let jd: Value = serde_json::from_str(o_dj.trim()).expect("valid JSON");
    assert_eq!(jd["live_local"]["outcome"], "Simulated");
    assert!(jd["live_local"]["hint"].is_null());
    assert!(jd["live_local"]["coverage"].get("checkout").is_none());

    // 4. P1-8 + P2-1: Direct mocked Try `pdd checkout --mock` (NO `--files`!) emits hint;
    //    `pdd display --mock` does NOT!
    let (c_tb, o_tb, e_tb) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["checkout", "--mock"],
        &[],
    );
    assert_eq!(c_tb, 0, "{o_tb}{e_tb}");
    assert!(o_tb.contains("Run pdd test for local proof."), "{o_tb}");

    let (c_td, o_td, e_td) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["display", "--mock"],
        &[],
    );
    assert_eq!(c_td, 0, "{o_td}{e_td}");
    assert!(!o_td.contains("Run pdd test for local proof."), "{o_td}");
}

#[test]
fn p1_9_prove_mock_exits_2_on_invalid_live_declarations() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    let repo = tmp.path().join("bad-live");
    init_git(&repo);
    fs::write(repo.join("pdd.json"), "{}\n").unwrap();
    commit_all(&repo, "init valid base");

    // Syntactically valid JSON with invalid live dependency (`mounts` forbidden on spawn)
    // AND an invalid verify field to prove live-decl validation runs BEFORE verify/config_errors!
    fs::write(
        repo.join("pdd.json"),
        r#"{
  "needs": {"pg": {"kind": "spawn", "image": "postgres", "mounts": ["/tmp"]}},
  "verify": {"timeout_minutes": 0}
}"#,
    )
    .unwrap();

    let (code, stdout, stderr) = run_pdd(
        &repo,
        &home,
        &state,
        None,
        &["prove", "--mock", "--trust-worktree"],
        &[],
    );
    assert_eq!(
        code, 2,
        "pdd prove --mock --trust-worktree with invalid live decl must exit 2: stdout={stdout} stderr={stderr}"
    );
    assert!(
        stderr.contains("pg") || stderr.contains("mount"),
        "{stderr}"
    );
}

#[test]
fn p1_10_real_open_non_tty_stdin_pipe_never_hangs_and_ci_suppresses_prompt() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let fake_client = tmp.path().join("fake-client");
    let log_file = tmp.path().join("calls.jsonl");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    write_fake_runtime_client(&fake_client, &log_file);

    let repo = tmp.path().join("headless-repo");
    init_git(&repo);
    fs::write(
        repo.join("pdd.json"),
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {
    "check": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]}
  }
}"#,
    )
    .unwrap();
    add_story(&repo, "my-app", "app", false);
    commit_all(&repo, "init headless");

    // Helper: spawn `pdd` with an OPEN non-TTY stdin pipe (never closed or written by parent!)
    // and ZERO `PDD_LIVE_LOCAL_INTERACTIVE` override, asserting bounded prompt-free exit.
    let run_bounded_open_stdin = |args: &[&str], extra: &[(&str, &str)]| -> (i32, String, String) {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
        cmd.args(args)
            .current_dir(&repo)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", &state)
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PDD_RUNTIME_CLIENT_PATH", &fake_client)
            .env("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")
            .env("PDD_RUNTIME_CLIENT_NO_BG_REFRESH", "1")
            .env_remove("PDD_LIVE_LOCAL_INTERACTIVE")
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        for (k, v) in extra {
            cmd.env(k, v);
        }
        let mut child = cmd.spawn().unwrap();
        // Deliberately HOLD child stdin handle open until after exit so any read_line() would deadlock!
        let _keep_stdin_open = child.stdin.take().unwrap();
        let deadline = Instant::now() + Duration::from_secs(15);
        loop {
            if let Some(_status) = child.try_wait().unwrap() {
                drop(_keep_stdin_open);
                let out = child.wait_with_output().unwrap();
                return (
                    out.status.code().unwrap_or(-1),
                    String::from_utf8_lossy(&out.stdout).into_owned(),
                    String::from_utf8_lossy(&out.stderr).into_owned(),
                );
            }
            if Instant::now() > deadline {
                let _ = child.kill();
                let _ = child.wait();
                panic!("{args:?} hung on open non-TTY stdin pipe!");
            }
            thread::sleep(Duration::from_millis(25));
        }
    };

    // 1. Check (`pdd test my-app`) with open non-TTY stdin + CI=true -> exits 3 without hanging or prompting!
    let (c_chk, _o_chk, e_chk) = run_bounded_open_stdin(&["test", "my-app"], &[("CI", "true")]);
    assert_eq!(c_chk, 3, "{e_chk}");
    assert!(!e_chk.contains("Approve this repo"), "{e_chk}");
    assert!(
        e_chk.contains("Local proof is not ready. Run pdd doctor, or pass --mock"),
        "{e_chk}"
    );

    // 2. Direct Try (`pdd my-app` and `pdd my-app --no-open`) with open non-TTY stdin ->
    //    opens ordinary mocked session + 1-line note instead of hanging!
    for argv in [&["my-app"][..], &["my-app", "--no-open"]] {
        let (c_try, o_try, e_try) = run_bounded_open_stdin(argv, &[("CI", "true")]);
        assert_eq!(c_try, 0, "{argv:?}: stdout={o_try} stderr={e_try}");
        assert!(o_try.contains("Try opened:"), "{o_try}");
        assert!(
            e_try.contains("Note: running mocked Prompt Space session"),
            "{e_try}"
        );
        assert!(!e_try.contains("Approve this repo"), "{e_try}");
    }

    // 3. CI=true suppresses approval prompt even when PDD_LIVE_LOCAL_INTERACTIVE=1 is set!
    let (c_ci, _o_ci, e_ci) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "my-app"],
        &[("CI", "true"), ("PDD_LIVE_LOCAL_INTERACTIVE", "1")],
    );
    assert_eq!(c_ci, 3, "{e_ci}");
    assert!(!e_ci.contains("Approve this repo"), "{e_ci}");
}

#[test]
fn p2_2_mock_conflicts_with_alt_modes_and_preserves_prompt_file_passthrough() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    let repo = tmp.path().join("alt-modes");
    init_git(&repo);
    add_story(&repo, "my-app", "app", false);
    commit_all(&repo, "init");

    // 1. `--mock` combined with `--jit`, `--target code`, `--target both`, or `--blind-build` exits 2!
    let alt_conflicts: &[&[&str]] = &[
        &["test", "my-app", "--mock", "--jit"],
        &["test", "my-app", "--mock", "--target", "code"],
        &["test", "my-app", "--mock", "--target", "both"],
        &["test", "my-app", "--mock", "--blind-build"],
    ];
    for argv in alt_conflicts {
        let (code, stdout, stderr) = run_pdd(&repo, &home, &state, None, argv, &[]);
        assert_eq!(code, 2, "{argv:?}: stdout={stdout} stderr={stderr}");
        assert!(stdout.is_empty(), "{argv:?}: stdout={stdout}");
        assert!(stderr.contains("--mock"), "{argv:?}: stderr={stderr}");
    }

    // 2. `pdd prompts/app.prompt.md --mock` preserves `--mock` as a program argument,
    //    while leading `pdd --mock prompts/app.prompt.md` and `pdd my-app --mock` parse `--mock` as PDD's flag!
    let passthrough = parse_argv(
        &["prompts/app.prompt.md".to_string(), "--mock".to_string()],
        |_| None,
    )
    .unwrap();
    assert_eq!(
        passthrough.operands,
        vec!["prompts/app.prompt.md".to_string(), "--mock".to_string()]
    );
    assert!(!passthrough.options.contains_key("--mock"));

    let leading = parse_argv(
        &["--mock".to_string(), "prompts/app.prompt.md".to_string()],
        |_| None,
    )
    .unwrap();
    assert_eq!(leading.operands, vec!["prompts/app.prompt.md".to_string()]);
    assert_eq!(leading.options.get("--mock"), Some(&OptionValue::Flag));

    let story_mock = parse_argv(&["my-app".to_string(), "--mock".to_string()], |w| {
        (w == "my-app").then(|| pdd_cli::parser::ResolvedDirectTarget {
            kind: "story".to_string(),
            operand: "my-app".to_string(),
        })
    })
    .unwrap();
    assert_eq!(story_mock.operands, vec!["my-app".to_string()]);
    assert_eq!(story_mock.options.get("--mock"), Some(&OptionValue::Flag));

    // Sanity check log helper stays exercised cleanly.
    let _ = read_log(&PathBuf::from("/nonexistent-log"));
}

#[test]
fn p1_7_multi_story_local_proof_shares_max_total_calls_in_plain_and_json() {
    let _slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let fake_client = tmp.path().join("fake-client");
    let log_file = tmp.path().join("calls.jsonl");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    write_fake_runtime_client(&fake_client, &log_file);

    let repo = tmp.path().join("multi-story-budget");
    init_git(&repo);
    fs::write(
        repo.join("pdd.json"),
        r#"{
  "needs": {"git": {"kind": "tool", "binary": "git"}},
  "runtime_parts": ["app"],
  "proof_clauses": {
    "story-a": {"parts": ["app"], "level": "Live-local", "needs": ["git"]},
    "story-b": {"parts": ["app"], "level": "Live-local", "needs": ["git"]}
  }
}"#,
    )
    .unwrap();
    add_story(&repo, "story-a", "a", true);
    add_story(&repo, "story-b", "b", true);
    commit_all(&repo, "init multi-story");
    approve_repo(&repo, &state);

    // 1. Plain-text multi-Story run with `--max-total-calls 5`:
    //    Sum of per-Story `--max-total-calls` forwarded across both Stories MUST be <= 5 (not 5 + 5 = 10)!
    let _ = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "--max-total-calls", "5"],
        &[],
    );
    let entries_plain = read_log(&log_file);
    assert_eq!(
        entries_plain.len(),
        2,
        "expected 2 Story runs: {entries_plain:?}"
    );
    let sum_plain: u64 = entries_plain
        .iter()
        .filter_map(|e| e["options"]["--max-total-calls"].as_u64())
        .sum();
    assert!(
        sum_plain <= 5,
        "plain-text multi-Story run multiplied --max-total-calls! entries={entries_plain:?}"
    );

    // 2. JSON multi-Story run with `--max-total-calls 5` (fake client reports 2 calls/Story):
    //    First Story gets 5, second Story gets 5 - 2 = 3 (strictly decremented, never 5 again)!
    fs::write(&log_file, "").unwrap();
    let (_, o_json, _) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "--json", "--max-total-calls", "5"],
        &[],
    );
    let entries_json = read_log(&log_file);
    assert_eq!(
        entries_json.len(),
        2,
        "expected 2 Story runs: {entries_json:?}"
    );
    assert_eq!(entries_json[0]["options"]["--max-total-calls"], 5);
    assert_eq!(entries_json[1]["options"]["--max-total-calls"], 3);
    let merged: Value = serde_json::from_str(o_json.trim()).expect("one valid merged JSON doc");
    assert_eq!(merged["batch_id"], "20261224-040000-fake");
    assert_eq!(merged["rows"].as_array().map(|a| a.len()), Some(2));
}

#[test]
fn wave_review_p1_regressions_empty_selection_split_scenario_part_scope_and_affected_json() {
    let tmp = tempfile::tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    let log_file = tmp.path().join("fake-client.log");
    let fake_client = tmp.path().join("fake-client");
    write_fake_runtime_client(&fake_client, &log_file);

    let repo = tmp.path().join("multi-clause-repo");
    init_git(&repo);
    fs::write(
        repo.join("pdd.json"),
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app", "worker"],
  "proof_clauses": {
    "checkout": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]},
    "sync": {"parts": ["app", "worker"], "level": "Live-local", "needs": ["sh"]}
  },
  "verify": {"checks": [{"id": "checkout", "when": ["**"], "run": "true"}]}
}"#,
    )
    .unwrap();
    add_story(&repo, "unrelated", "unrelated", false);
    add_story(&repo, "checkout", "checkout", false);
    add_story(&repo, "sync-app", "sync-app", false);
    // Split scenario file belonging to checkout Story (`tests/checkout.declined.json`).
    fs::write(
        repo.join("tests/checkout.declined.json"),
        r#"{
  "schema_version": "prompt-runtime.program-scenario.v1",
  "story_path": "user_stories/checkout.md",
  "criteria": [{"id": "AC1", "text": "checkout declined"}],
  "steps": [{"step_id": "s1", "entry_path": "prompts/checkout.prompt.md", "operation": "run", "input": {}, "checks": [{"criterion_id": "AC1", "target": "result", "path": "", "op": "equals", "value": "ok"}]}]
}"#,
    )
    .unwrap();
    commit_all(&repo, "init multi-clause repo");

    // 1. Explicit `--sandbox os` on `unrelated` MUST NOT execute unrelated `checkout`/`sync`
    //    clauses and MUST return Not proved (exit 3).
    let (c_unrel, o_unrel, e_unrel) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "unrelated", "--sandbox", "os"],
        &[],
    );
    assert_eq!(
        c_unrel, 3,
        "explicit --sandbox os on unrelated Story must not run unrelated clauses: stdout={o_unrel} stderr={e_unrel}"
    );
    assert!(
        !o_unrel.contains("checkout") && !o_unrel.contains("sync"),
        "unrelated Story must not report unrelated clauses: {o_unrel}"
    );

    // 2. Split scenario `tests/checkout.declined.json` MUST match `checkout` clause and enter
    //    automatic local proof (unapproved -> exit 3, never silently falling back to mocked 0).
    let (c_split, o_split, e_split) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "tests/checkout.declined.json"],
        &[],
    );
    assert_eq!(
        c_split, 3,
        "split scenario tests/checkout.declined.json must activate automatic local proof: stdout={o_split} stderr={e_split}"
    );

    // 2b. Dotted prompt name `prompts/checkout.audit.prompt.md` MUST NOT match `checkout` clause!
    add_story(&repo, "checkout.audit", "checkout.audit", false);
    commit_all(&repo, "add dotted checkout.audit prompt");
    let (c_dot, o_dot, e_dot) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "prompts/checkout.audit.prompt.md"],
        &[],
    );
    assert_eq!(
        c_dot, 0,
        "dotted prompt prompts/checkout.audit.prompt.md must NOT trigger unrelated checkout clause: stdout={o_dot} stderr={e_dot}"
    );

    // 3. Part-scoped mocked Check `pdd test sync-app --mock --json` MUST credit ONLY `app`
    //    and leave unexecuted sibling part `worker` as Not proved.
    let (c_part, o_part, e_part) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "sync-app", "--mock", "--json"],
        &[],
    );
    assert_eq!(c_part, 0, "stdout={o_part} stderr={e_part}");
    let part_json: Value = serde_json::from_str(o_part.trim()).expect("valid JSON");
    assert_eq!(
        part_json["live_local"]["coverage"]["sync"]["parts"]["app"],
        "Simulated"
    );
    assert_eq!(
        part_json["live_local"]["coverage"]["sync"]["parts"]["worker"], "Not proved",
        "sync-app must NOT credit unexecuted worker part: {part_json}"
    );

    // 4. `pdd test --affected --json` MUST NOT manufacture simulated live_local coverage for
    //    clauses that did not run.
    fs::write(
        repo.join("prompts/unrelated.prompt.md"),
        "# unrelated v2
",
    )
    .unwrap();
    let (c_aff, o_aff, e_aff) = run_pdd(
        &repo,
        &home,
        &state,
        Some(&fake_client),
        &["test", "--affected", "--json"],
        &[],
    );
    assert_eq!(c_aff, 0, "stdout={o_aff} stderr={e_aff}");
    let aff_json: Value = serde_json::from_str(o_aff.trim()).expect("valid JSON");
    assert!(
        aff_json.get("live_local").is_none(),
        "--affected --json must not fabricate live_local coverage: {aff_json}"
    );
}
