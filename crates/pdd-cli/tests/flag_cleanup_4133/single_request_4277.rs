use pdd_cli::completion::render_completion;
use pdd_cli::dispatch::build_test_check_options;
use pdd_cli::{parse_argv, OptionValue};
use serde_json::json;
use std::fs;
use std::io::ErrorKind;
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::{tempdir, TempDir};

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

struct Sandbox {
    _dir: TempDir,
    home: PathBuf,
    state: PathBuf,
    bin: PathBuf,
}

fn sandbox() -> Sandbox {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let bin = dir.path().join("bin");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&bin).unwrap();
    #[cfg(unix)]
    {
        let gh = bin.join("gh");
        fs::write(
            &gh,
            "#!/bin/sh\nif [ \"$1\" = auth ] && [ \"$2\" = token ]; then echo ghp_fake_token_123456; exit 0; fi\nif [ \"$1\" = api ]; then echo '{\"login\":\"octo\",\"id\":4242}'; exit 0; fi\nexit 0\n",
        )
        .unwrap();
        fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();
    }
    Sandbox {
        home,
        state: dir.path().join("state"),
        bin,
        _dir: dir,
    }
}

fn write_project(root: &Path) {
    let st = Command::new("git")
        .args(["init", "-q"])
        .current_dir(root)
        .status()
        .unwrap();
    assert!(st.success());
    for args in [
        &["config", "user.email", "test@example.com"][..],
        &["config", "user.name", "Test User"],
    ] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(root)
            .status()
            .unwrap()
            .success());
    }
    let write = |rel: &str, body: &str| {
        let p = root.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, body).unwrap();
    };
    write(
        "prompts/orders.prompt.md",
        "# Orders\n\nHandles orders.\n\n## Rules\n\n### `place`\n\nReturn `{ \"status\": \"placed\" }`.\n",
    );
    write(
        "user_stories/orders.md",
        "# Orders\n\n## Acceptance criteria\n\n1. **place-order** Placing returns \"placed\".\n",
    );
    write(
        "tests/orders.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/orders.prompt.md",
            "steps": [{
                "id": "s1",
                "op": "place",
                "input": { "item": "tea" },
                "checks": { "place-order": [["result", "/status", "=", "placed"]] }
            }]
        }))
        .unwrap(),
    );
    assert!(Command::new("git")
        .args(["add", "-A"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args(["commit", "-q", "-m", "fixture"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
}

fn run_pdd(cwd: &Path, sb: &Sandbox, origin: &str, args: &[&str]) -> (i32, String, String) {
    let path = format!(
        "{}:{}",
        sb.bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
    cmd.args(args)
        .current_dir(cwd)
        .env("HOME", &sb.home)
        .env("XDG_CONFIG_HOME", sb.home.join("config"))
        .env("PDD_STATE_DIR", &sb.state)
        .env("PDD_RUNTIME_URL", origin)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_TELEMETRY", "0")
        .env("PDD_RUNTIME_CLIENT_NO_BG_REFRESH", "1")
        .env("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")
        .env("PATH", path)
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN");
    let out = cmd.output().unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn single_request_help_parser_and_completion_contract() {
    let repo = tempdir().unwrap();
    let path_env = std::env::var("PATH").unwrap_or_default();

    // Isolated offline help check matching issue #4277 acceptance criteria.
    for args in [
        &["test", "--single-request", "--help"][..],
        &["test", "--no-restart-replacement", "--help"][..],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(repo.path())
            .env_clear()
            .env("PATH", &path_env)
            .env("HOME", "/dev/null")
            .env("PDD_TELEMETRY", "0")
            .env("PDD_OFFLINE", "1")
            .env("PDD_NO_UPDATE_CHECK", "1")
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "{args:?}: {stderr}");
        assert!(stderr.is_empty(), "{args:?}: unexpected stderr: {stderr}");
        assert!(stdout.contains("Usage: pdd test"), "{args:?}: {stdout}");
        assert!(
            stdout.lines().count() <= 30,
            "{args:?} exceeded 30 lines ({}):\n{stdout}",
            stdout.lines().count()
        );
        for line in stdout.lines() {
            assert!(
                line.chars().count() <= 79,
                "{args:?} line exceeded 79 cols: {line:?}"
            );
        }
    }

    // Full help documents both flags cleanly.
    let sb = sandbox();
    let (code, full, err) = run_pdd(
        repo.path(),
        &sb,
        "http://127.0.0.1:9",
        &["test", "--help", "--all"],
    );
    assert_eq!(code, 0, "{err}");
    assert!(full.contains("--single-request"), "{full}");
    assert!(full.contains("--no-restart-replacement"), "{full}");

    // Parser and CheckOptions build independently for --single-request and --no-restart-replacement.
    let single_plan = parse_argv(
        &[
            "test",
            "tests/orders.json",
            "--single-request",
            "--cache-clear",
        ]
        .map(String::from),
        |_| None,
    )
    .unwrap();
    assert_eq!(
        single_plan.options.get("--single-request"),
        Some(&OptionValue::Flag)
    );
    let single_opts = build_test_check_options(&single_plan);
    assert!(single_opts.single_request);
    assert!(!single_opts.no_restart_replacement);
    assert!(single_opts.cache_clear);

    let restart_plan = parse_argv(
        &["test", "tests/orders.json", "--no-restart-replacement"].map(String::from),
        |_| None,
    )
    .unwrap();
    let restart_opts = build_test_check_options(&restart_plan);
    assert!(!restart_opts.single_request);
    assert!(restart_opts.no_restart_replacement);

    for shell in ["bash", "zsh"] {
        let script = render_completion(shell).unwrap();
        assert!(
            script.contains("--single-request"),
            "{shell} completion missing --single-request"
        );
    }
}

#[test]
fn single_request_rejects_incompatible_modes_without_network() {
    let repo = tempdir().unwrap();
    write_project(repo.path());
    let sb = sandbox();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());

    let cases: &[&[&str]] = &[
        &["test", "--single-request", "--files"],
        &["test", "--single-request", "--affected", "--files"],
        &["test", "--single-request", "--read"],
        &[
            "test",
            "--single-request",
            "--retry",
            "20261220-120000-ab12",
        ],
        &[
            "test",
            "--single-request",
            "--reconcile",
            "20261220-120000-ab12",
        ],
        &["test", "--single-request", "--reconcile-stale"],
        &["test", "--single-request", "--explain-bindings"],
        &["test", "--single-request", "--target", "code"],
        &["test", "--single-request", "--target", "both"],
        &["test", "--single-request", "--blind-build"],
        &["test", "--single-request", "--jit"],
        &[
            "test",
            "--single-request",
            "--screen",
            "http://127.0.0.1:8080",
            "--drawing",
            "views/a.ui.svg",
        ],
        &[
            "test",
            "--single-request",
            "--request",
            "11111111-1111-4111-8111-111111111111",
        ],
    ];
    for argv in cases {
        let (code, out, err) = run_pdd(repo.path(), &sb, &origin, argv);
        assert_eq!(code, 2, "{argv:?}: stdout={out} stderr={err}");
        assert!(out.is_empty(), "{argv:?}: stdout={out}");
        assert!(!err.trim().is_empty(), "{argv:?}: expected stderr guidance");
    }
    match listener.accept() {
        Err(e) if e.kind() == ErrorKind::WouldBlock => {}
        other => {
            panic!("incompatible --single-request flags must not reach network: {other:?}")
        }
    }
}

#[cfg(unix)]
#[test]
fn single_request_launcher_forwards_boolean_and_fails_closed_on_legacy_client() {
    use serde_json::Value;

    let repo = tempdir().unwrap();
    write_project(repo.path());
    let sb = sandbox();
    let stub = tempdir().unwrap();
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let launcher = repo_root.join("bin/pdd.mjs");
    let runner = repo_root.join("runtime-jit/runtime-runner.mjs");

    let write_client = |dir: &Path, version: &str, capture: &Path, support_line: &str| {
        fs::create_dir_all(dir.join("src/runtime")).unwrap();
        fs::write(
            dir.join("package.json"),
            format!(
                r#"{{"name":"@promptdriven/runtime-client","version":"{version}","type":"module"}}"#
            ),
        )
        .unwrap();
        fs::write(
            dir.join("src/index.mjs"),
            "export * from './runtime/index.mjs';\n",
        )
        .unwrap();
        fs::write(
            dir.join("src/runtime/index.mjs"),
            format!(
                r#"import fs from 'node:fs';
export async function runCheck(input, ports) {{
  fs.writeFileSync({capture:?}, JSON.stringify({{
words: input.words,
options: input.options,
cache: input.cache
  }}));
  const row = {{
story: 'orders',
test: 'tests/orders.json',
state: 'passed',
checks: {{ passed: 1, total: 1 }}
  }};
  if (input.options?.['--json']) {{
ports.stdout.write(JSON.stringify({{ exit_code: 0, rows: [row], warnings: [] }}) + '\n');
  }}
  return 0;
}}
{support_line}
"#,
                capture = capture.display().to_string(),
            ),
        )
        .unwrap();
    };

    let run_via_launcher = |client_dir: &Path, args: &[&str]| -> (i32, String, String) {
        let path = format!(
            "{}:{}",
            sb.bin.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let out = Command::new("node")
            .arg(&launcher)
            .args(args)
            .current_dir(repo.path())
            .env("HOME", &sb.home)
            .env("XDG_CONFIG_HOME", sb.home.join("config"))
            .env("PDD_STATE_DIR", &sb.state)
            .env("PDD_NATIVE_BIN", env!("CARGO_BIN_EXE_pdd"))
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .env("PDD_RUNTIME_CLIENT_PATH", client_dir)
            .env("PDD_RUNTIME_URL", "http://127.0.0.1:9")
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PDD_TELEMETRY", "0")
            .env("PDD_NO_OPEN", "1")
            .env("PDD_RUNTIME_CLIENT_NO_BG_REFRESH", "1")
            .env("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")
            .env("PATH", path)
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN")
            .output()
            .unwrap();
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };

    // 1. Capable client receives exact boolean forwarding for --single-request without altering --no-restart-replacement.
    let capable_dir = stub.path().join("capable");
    let capable_capture = stub.path().join("capable-capture.json");
    write_client(
        &capable_dir,
        "2.6.0",
        &capable_capture,
        "Object.defineProperty(runCheck, 'supportsSingleRequest', { value: true });",
    );

    let (code, out, err) = run_via_launcher(
        &capable_dir,
        &[
            "test",
            "tests/orders.json",
            "--single-request",
            "--cache-clear",
            "--max-calls",
            "5",
            "--max-total-calls",
            "12",
            "--json",
        ],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let captured: Value =
        serde_json::from_str(&fs::read_to_string(&capable_capture).unwrap()).unwrap();
    assert_eq!(captured["options"]["--single-request"], json!(true));
    assert_eq!(captured["options"]["--cache-clear"], json!(true));
    assert_eq!(captured["options"]["--max-calls"], json!(5));
    assert_eq!(captured["options"]["--max-total-calls"], json!(12));
    assert!(captured["options"]
        .get("--no-restart-replacement")
        .is_none());

    // Control: --no-restart-replacement forwards cleanly without setting --single-request.
    let _ = fs::remove_file(&capable_capture);
    let (code, out, err) = run_via_launcher(
        &capable_dir,
        &[
            "test",
            "tests/orders.json",
            "--no-restart-replacement",
            "--cache-clear",
            "--json",
        ],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let captured: Value =
        serde_json::from_str(&fs::read_to_string(&capable_capture).unwrap()).unwrap();
    assert_eq!(captured["options"]["--no-restart-replacement"], json!(true));
    assert!(captured["options"].get("--single-request").is_none());

    // 2. Legacy clients lacking runCheck.supportsSingleRequest === true refuse fail-closed BEFORE dispatch.
    for (label, support_line) in [
        ("missing", ""),
        (
            "false",
            "Object.defineProperty(runCheck, 'supportsSingleRequest', { value: false });",
        ),
        (
            "nonbool",
            "Object.defineProperty(runCheck, 'supportsSingleRequest', { value: 'true' });",
        ),
    ] {
        let legacy_dir = stub.path().join(format!("legacy-{label}"));
        let legacy_capture = stub.path().join(format!("legacy-{label}-capture.json"));
        write_client(&legacy_dir, "2.4.1", &legacy_capture, support_line);

        let (code, out, err) = run_via_launcher(
            &legacy_dir,
            &[
                "test",
                "tests/orders.json",
                "--single-request",
                "--cache-clear",
            ],
        );
        assert_eq!(
            code, 5,
            "legacy ({label}) must fail closed with exit 5 before dispatch: stdout={out}\nstderr={err}"
        );
        assert!(out.is_empty(), "legacy ({label}) stdout={out}");
        assert!(
            err.contains("--single-request")
                && err.contains("supportsSingleRequest")
                && err.contains("pdd update"),
            "legacy ({label}) stderr={err}"
        );
        assert!(
            !legacy_capture.exists(),
            "legacy ({label}) must NEVER dispatch to runCheck"
        );

        // Control: legacy client without --single-request still dispatches normally.
        let (code, out, err) = run_via_launcher(
            &legacy_dir,
            &[
                "test",
                "tests/orders.json",
                "--no-restart-replacement",
                "--json",
            ],
        );
        assert_eq!(
            code, 0,
            "legacy control ({label}): stdout={out}\nstderr={err}"
        );
        assert!(
            legacy_capture.exists(),
            "legacy control ({label}) should dispatch"
        );
    }
}

#[cfg(unix)]
#[test]
fn single_request_packaged_launcher_injected_fake_client_offline_acceptance_suite() {
    use serde_json::Value;
    use std::io::{Read, Write};
    use std::sync::{Arc, Mutex};
    use std::thread;
    use std::time::Duration;

    let repo = tempdir().unwrap();
    write_project(repo.path());
    // Add a second step to orders.json (so cap=1 is below the 2-step floor) and a second scenario beta.json.
    let write = |rel: &str, body: &str| {
        let p = repo.path().join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, body).unwrap();
    };
    write(
        "prompts/orders.prompt.md",
        "# Orders\n\nHandles orders.\n\n## Rules\n\n### `place`\nReturn `{ \"status\": \"placed\" }`.\n\n### `cancel`\nReturn `{ \"status\": \"cancelled\" }`.\n",
    );
    write(
        "user_stories/orders.md",
        "# Orders\n\n## Acceptance criteria\n\n1. **place-order** Placing returns \"placed\".\n2. **cancel-order** Cancelling returns \"cancelled\".\n",
    );
    write(
        "tests/orders.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/orders.prompt.md",
            "steps": [
                {
                    "id": "s1",
                    "op": "place",
                    "input": { "item": "tea" },
                    "checks": { "place-order": [["result", "/status", "=", "placed"]] }
                },
                {
                    "id": "s2",
                    "op": "cancel",
                    "input": { "order_id": "ord-1" },
                    "checks": { "cancel-order": [["result", "/status", "=", "cancelled"]] }
                }
            ]
        }))
        .unwrap(),
    );
    write(
        "user_stories/beta.md",
        "# Beta\n\n## Acceptance criteria\n\n1. **beta-ok** Placing returns \"placed\".\n",
    );
    write(
        "tests/beta.json",
        &serde_json::to_string_pretty(&json!({
            "entry_path": "prompts/orders.prompt.md",
            "steps": [
                {
                    "id": "b1",
                    "op": "place",
                    "input": { "item": "coffee" },
                    "checks": { "beta-ok": [["result", "/status", "=", "placed"]] }
                }
            ]
        }))
        .unwrap(),
    );
    for args in [&["add", "-A"][..], &["commit", "-q", "-m", "two scenarios"]] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(repo.path())
            .status()
            .unwrap()
            .success());
    }

    let sb = sandbox();
    let stub = tempdir().unwrap();
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let launcher = repo_root.join("bin/pdd.mjs");
    let runner = repo_root.join("runtime-jit/runtime-runner.mjs");

    // Injected fake @promptdriven/runtime-client implementing the strict single-request protocol
    // over HTTP against our localhost mock server (zero external runtime-client install needed).
    let client_dir = stub.path().join("fake-client");
    fs::create_dir_all(client_dir.join("src/runtime")).unwrap();
    fs::write(
        client_dir.join("package.json"),
        r#"{"name":"@promptdriven/runtime-client","version":"2.6.0","type":"module"}"#,
    )
    .unwrap();
    fs::write(
        client_dir.join("src/index.mjs"),
        "export * from './runtime/index.mjs';\n",
    )
    .unwrap();
    fs::write(
        client_dir.join("src/runtime/index.mjs"),
        r#"import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';

export async function runCheck(input, ports) {
  const opts = input.options ?? {};
  const singleRequest = opts['--single-request'] === true;
  const words = Array.isArray(input.words) ? input.words : [];
  if (singleRequest && words.length > 1) {
ports.stderr.write('--single-request requires one scenario. Select one test path, for example pdd test tests/example.json --single-request.\n');
return 2;
  }
  const target = words[0] ?? 'tests/orders.json';
  const scenario = JSON.parse(fs.readFileSync(path.join(input.cwd, target), 'utf8'));
  const stepCount = Array.isArray(scenario.steps) ? scenario.steps.length : 1;
  for (const flag of ['--max-calls', '--max-total-calls']) {
if (typeof opts[flag] === 'number' && opts[flag] < stepCount) {
  const msg = `Check requires at least ${stepCount} AI calls for its selected steps, but has ${flag} ${opts[flag]}. No Check was sent.`;
  const row = {
    story: 'orders',
    test: target,
    state: 'not run',
    unsent: true,
    calls: 0,
    reason: { code: 'minimum-call-budget', message: msg },
  };
  if (opts['--json']) {
    ports.stdout.write(JSON.stringify({ exit_code: 5, rows: [row], warnings: [] }) + '\n');
  } else {
    ports.stderr.write(`${msg}\n`);
  }
  return 5;
}
  }
  const origin = (ports.env?.PDD_RUNTIME_URL ?? 'http://127.0.0.1:9').replace(/\/$/, '');
  const fetchFn = ports.fetch ?? globalThis.fetch;
  let lastReply = null;
  for (let attempt = 1; attempt <= 2; attempt += 1) {
const requestId = crypto.randomUUID();
const res = await fetchFn(`${origin}/v1/check`, {
  method: 'POST',
  headers: { 'content-type': 'application/json' },
  body: JSON.stringify({
    requestId,
    test: target,
    single_request: singleRequest,
    no_restart_replacement: opts['--no-restart-replacement'] === true,
    cache_clear: opts['--cache-clear'] === true,
    max_calls: opts['--max-calls'] ?? null,
    max_total_calls: opts['--max-total-calls'] ?? null,
  }),
});
const doc = await res.json();
lastReply = doc;
const isZeroWorkCapacity = doc.state === 'refused'
  && doc.dispatch === 'not_started'
  && doc.job_created === false
  && doc.accounting_complete === true
  && doc.usage?.accounting_complete === true
  && doc.usage?.calls === 0
  && doc.usage?.provider_calls === 0;
const isCapacity = doc.state === 'refused'
  && Array.isArray(doc.result?.refusals)
  && doc.result.refusals.some(r => r.code === 'server-full');
if (isCapacity) {
  if (isZeroWorkCapacity) {
    if (singleRequest) {
      const row = { story: 'orders', test: target, state: 'refused', calls: 0, accounting_complete: true, request_id: requestId };
      if (opts['--json']) ports.stdout.write(JSON.stringify({ exit_code: 4, rows: [row], warnings: [] }) + '\n');
      return 4;
    }
    continue;
  }
  const row = {
    story: 'orders',
    test: target,
    state: 'partial',
    calls: 'unknown',
    accounting_complete: false,
    why: 'The Check capacity response does not prove complete zero-work accounting. Usage is unknown.',
    request_id: requestId,
  };
  if (opts['--json']) ports.stdout.write(JSON.stringify({ exit_code: 3, rows: [row], warnings: [] }) + '\n');
  return 3;
}
const row = {
  story: 'orders',
  test: target,
  state: doc.state ?? 'passed',
  calls: doc.usage?.calls ?? 0,
  accounting_complete: doc.usage?.accounting_complete === true,
  checks: { passed: stepCount, total: stepCount },
  request_id: requestId,
};
if (opts['--json']) ports.stdout.write(JSON.stringify({ exit_code: 0, rows: [row], warnings: [] }) + '\n');
return 0;
  }
  if (opts['--json']) ports.stdout.write(JSON.stringify({ exit_code: 4, rows: [{ test: target, state: 'refused', calls: 0, lastReply }], warnings: [] }) + '\n');
  return 4;
}
Object.defineProperty(runCheck, 'supportsSingleRequest', { value: true });
"#,
    )
    .unwrap();

    #[derive(Clone)]
    enum MockMode {
        ZeroWorkThenPass,
        ConflictingUsageThenPass,
        ImmediateSuccess,
    }

    let start_server = |mode: MockMode| -> (String, Arc<Mutex<Vec<Value>>>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let posts: Arc<Mutex<Vec<Value>>> = Arc::new(Mutex::new(Vec::new()));
        let posts_bg = Arc::clone(&posts);
        thread::spawn(move || {
            for stream in listener.incoming() {
                let Ok(mut stream) = stream else { break };
                let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                let mut buf = Vec::new();
                let mut tmp = [0u8; 4096];
                let header_end = loop {
                    let Ok(n) = stream.read(&mut tmp) else {
                        break 0;
                    };
                    if n == 0 {
                        break 0;
                    }
                    buf.extend_from_slice(&tmp[..n]);
                    if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
                        break pos + 4;
                    }
                };
                if header_end == 0 {
                    continue;
                }
                let head = String::from_utf8_lossy(&buf[..header_end]).to_string();
                let len = head
                    .split("\r\n")
                    .filter_map(|l| l.split_once(':'))
                    .find(|(k, _)| k.trim().eq_ignore_ascii_case("content-length"))
                    .and_then(|(_, v)| v.trim().parse::<usize>().ok())
                    .unwrap_or(0);
                let mut body = buf[header_end..].to_vec();
                while body.len() < len {
                    let Ok(n) = stream.read(&mut tmp) else { break };
                    if n == 0 {
                        break;
                    }
                    body.extend_from_slice(&tmp[..n]);
                }
                body.truncate(len);
                let req_json: Value = serde_json::from_slice(&body).unwrap_or(Value::Null);
                let attempt = {
                    let mut guard = posts_bg.lock().unwrap();
                    guard.push(req_json.clone());
                    guard.len()
                };
                let rid = req_json["requestId"]
                    .as_str()
                    .unwrap_or("00000000-0000-4000-8000-000000000000");
                let reply = match (&mode, attempt) {
                    (MockMode::ZeroWorkThenPass, 1) => json!({
                        "id": rid,
                        "requestId": rid,
                        "command": "check",
                        "state": "refused",
                        "dispatch": "not_started",
                        "job_created": false,
                        "accounting_complete": true,
                        "result": { "refusals": [{ "code": "server-full", "details": { "retryable": true, "retry_after": 1 } }] },
                        "usage": { "calls": 0, "provider_calls": 0, "accounting_complete": true }
                    }),
                    (MockMode::ConflictingUsageThenPass, 1) => json!({
                        "id": rid,
                        "requestId": rid,
                        "command": "check",
                        "state": "refused",
                        "dispatch": "not_started",
                        "job_created": false,
                        "accounting_complete": false,
                        "result": { "refusals": [{ "code": "server-full", "details": { "retryable": true, "retry_after": 1 } }] },
                        "usage": { "calls": 0, "unknown_calls": 1, "accounting_complete": false }
                    }),
                    _ => json!({
                        "id": rid,
                        "requestId": rid,
                        "command": "check",
                        "state": "passed",
                        "usage": { "calls": 3, "accounting_complete": true }
                    }),
                };
                let payload = reply.to_string();
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                    payload.len(),
                    payload
                );
                let _ = stream.write_all(resp.as_bytes());
            }
        });
        (origin, posts)
    };

    let run_via_launcher = |origin: &str, args: &[&str]| -> (i32, String, String) {
        let path = format!(
            "{}:{}",
            sb.bin.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let out = Command::new("node")
            .arg(&launcher)
            .args(args)
            .current_dir(repo.path())
            .env("HOME", &sb.home)
            .env("XDG_CONFIG_HOME", sb.home.join("config"))
            .env("PDD_STATE_DIR", &sb.state)
            .env("PDD_NATIVE_BIN", env!("CARGO_BIN_EXE_pdd"))
            .env("PDD_RUNTIME_RUNNER_PATH", &runner)
            .env("PDD_RUNTIME_CLIENT_PATH", &client_dir)
            .env("PDD_RUNTIME_URL", origin)
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PDD_TELEMETRY", "0")
            .env("PDD_NO_OPEN", "1")
            .env("PDD_RUNTIME_CLIENT_NO_BG_REFRESH", "1")
            .env("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")
            .env("PATH", path)
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN")
            .output()
            .unwrap();
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };

    // 1. Complete zero-work capacity refusal stops at 1 POST (exit 4, calls=0).
    let (origin, posts) = start_server(MockMode::ZeroWorkThenPass);
    let (code, out, err) = run_via_launcher(
        &origin,
        &[
            "test",
            "tests/orders.json",
            "--single-request",
            "--cache-clear",
            "--json",
        ],
    );
    assert_eq!(code, 4, "stdout={out}\nstderr={err}");
    assert_eq!(posts.lock().unwrap().len(), 1);
    let doc: Value = serde_json::from_str(out.trim()).unwrap();
    assert_eq!(doc["rows"][0]["calls"], json!(0));
    assert_eq!(doc["rows"][0]["state"], json!("refused"));

    // 2. Missing/conflicting usage stops at 1 POST (exit 3, calls="unknown").
    let (origin, posts) = start_server(MockMode::ConflictingUsageThenPass);
    let (code, out, err) = run_via_launcher(
        &origin,
        &[
            "test",
            "tests/orders.json",
            "--single-request",
            "--cache-clear",
            "--json",
        ],
    );
    assert_eq!(code, 3, "stdout={out}\nstderr={err}");
    assert_eq!(posts.lock().unwrap().len(), 1);
    let doc: Value = serde_json::from_str(out.trim()).unwrap();
    assert_eq!(doc["rows"][0]["calls"], json!("unknown"));
    assert_eq!(doc["rows"][0]["accounting_complete"], json!(false));
    assert_eq!(doc["rows"][0]["state"], json!("partial"));

    // 3. Single success succeeds (exit 0, calls=3) and forwards both caps.
    let (origin, posts) = start_server(MockMode::ImmediateSuccess);
    let (code, out, err) = run_via_launcher(
        &origin,
        &[
            "test",
            "tests/orders.json",
            "--single-request",
            "--cache-clear",
            "--max-calls",
            "7",
            "--max-total-calls",
            "9",
            "--json",
        ],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    {
        let seen = posts.lock().unwrap();
        assert_eq!(seen.len(), 1);
        assert_eq!(seen[0]["max_calls"], json!(7));
        assert_eq!(seen[0]["max_total_calls"], json!(9));
        assert_eq!(seen[0]["single_request"], json!(true));
    }
    let doc: Value = serde_json::from_str(out.trim()).unwrap();
    assert_eq!(doc["rows"][0]["calls"], json!(3));
    assert_eq!(doc["rows"][0]["state"], json!("passed"));

    // 4. Both --max-calls and --max-total-calls caps are enforced below the 2-step floor (0 POSTs).
    for flag in ["--max-calls", "--max-total-calls"] {
        let (origin, posts) = start_server(MockMode::ImmediateSuccess);
        let (code, out, err) = run_via_launcher(
            &origin,
            &[
                "test",
                "tests/orders.json",
                "--single-request",
                "--cache-clear",
                flag,
                "1",
                "--json",
            ],
        );
        assert_eq!(code, 5, "{flag}=1: stdout={out}\nstderr={err}");
        assert_eq!(
            posts.lock().unwrap().len(),
            0,
            "{flag}=1 must submit 0 POSTs"
        );
        let doc: Value = serde_json::from_str(out.trim()).unwrap();
        assert_eq!(doc["rows"][0]["state"], json!("not run"));
        assert_eq!(doc["rows"][0]["unsent"], json!(true));
        assert_eq!(
            doc["rows"][0]["reason"]["code"],
            json!("minimum-call-budget")
        );
        assert!(
            doc["rows"][0]["reason"]["message"]
                .as_str()
                .is_some_and(|m| m.contains(flag)),
            "{flag} missing in cap message: {doc}"
        );
    }

    // 5. Multi-scenario selection is rejected under --single-request (exit 2, 0 POSTs).
    let (origin, posts) = start_server(MockMode::ImmediateSuccess);
    let (code, _out, err) = run_via_launcher(
        &origin,
        &[
            "test",
            "tests/orders.json",
            "tests/beta.json",
            "--single-request",
            "--cache-clear",
        ],
    );
    assert_eq!(code, 2, "stderr={err}");
    assert!(
        err.contains("--single-request requires one scenario"),
        "{err}"
    );
    assert_eq!(posts.lock().unwrap().len(), 0);

    // 6 & 7. Ordinary mode AND --no-restart-replacement preserve two-ID proven-zero-work recovery.
    for (label, extra) in [
        ("ordinary", &[][..]),
        ("no-restart-replacement", &["--no-restart-replacement"][..]),
    ] {
        let (origin, posts) = start_server(MockMode::ZeroWorkThenPass);
        let mut argv = vec!["test", "tests/orders.json", "--cache-clear", "--json"];
        argv.extend_from_slice(extra);
        let (code, out, err) = run_via_launcher(&origin, &argv);
        assert_eq!(code, 0, "{label}: stdout={out}\nstderr={err}");
        let seen = posts.lock().unwrap();
        assert_eq!(seen.len(), 2, "{label} must perform 2-POST recovery");
        assert_ne!(
            seen[0]["requestId"], seen[1]["requestId"],
            "{label} must use two distinct request IDs"
        );
        let doc: Value = serde_json::from_str(out.trim()).unwrap();
        assert_eq!(doc["rows"][0]["calls"], json!(3));
    }
}
