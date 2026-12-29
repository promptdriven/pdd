//! Client JIT CLI wiring (`prompts/cli/client-jit-cli.prompt.md`): parsing, argument guards,
//! Node preflight, bridge delegation through real subprocesses, and proof that ordinary
//! commands never start Node.

use pdd_cli::dispatch::jit_request_for_plan;
use pdd_cli::{parse_argv, OptionValue};
use pdd_runtime::jit::{
    check_node, workspace_id_for, JitCommand, NodeCheck, NODE_REQUIRED_MESSAGE,
};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use tempfile::{tempdir, TempDir};

fn argv(words: &[&str]) -> Vec<String> {
    words.iter().map(|s| (*s).to_string()).collect()
}

fn parse(words: &[&str]) -> pdd_cli::ParsedPlan {
    parse_argv(&argv(words), |_| None).expect("parses")
}

#[test]
fn parses_jit_routes_and_builds_bridge_argv() {
    let plan = parse(&["jit", "status", "--json"]);
    assert_eq!(plan.command_id, "jit.status");
    assert_eq!(plan.local, "jit");
    let req = jit_request_for_plan(&plan).unwrap();
    assert_eq!(req.command, JitCommand::Status);
    assert_eq!(req.args, argv(&["--json"]));
    assert!(req.json);

    let plan = parse(&[
        "jit",
        "compile",
        "prompts/calc.prompt.md",
        "--operation",
        "add",
        "--force",
        "--provider",
        "codex",
        "--json",
    ]);
    assert_eq!(plan.command_id, "jit.compile");
    let req = jit_request_for_plan(&plan).unwrap();
    assert_eq!(req.command, JitCommand::Compile);
    assert_eq!(
        req.args,
        argv(&[
            "prompts/calc.prompt.md",
            "--operation",
            "add",
            "--force",
            "--provider",
            "codex",
            "--json"
        ])
    );

    let plan_pin = parse(&[
        "jit",
        "compile",
        "prompts/calc.prompt.md",
        "--provider",
        "codex",
        "--model",
        "gpt-5.4",
        "--effort",
        "high",
        "--strict-compiler",
        "--json",
    ]);
    let req_pin = jit_request_for_plan(&plan_pin).unwrap();
    assert_eq!(req_pin.command, JitCommand::Compile);
    assert_eq!(
        req_pin.args,
        argv(&[
            "prompts/calc.prompt.md",
            "--provider",
            "codex",
            "--model",
            "gpt-5.4",
            "--effort",
            "high",
            "--strict-compiler",
            "--json"
        ])
    );

    let req = jit_request_for_plan(&parse(&["jit", "compile"])).unwrap();
    assert!(req.args.is_empty());
    assert!(!req.json);

    let req = jit_request_for_plan(&parse(&["jit", "invalidate", "--all"])).unwrap();
    assert_eq!(req.command, JitCommand::Invalidate);
    assert_eq!(req.args, argv(&["--all"]));
    let req = jit_request_for_plan(&parse(&[
        "jit",
        "invalidate",
        "prompts/a.prompt.md",
        "--json",
    ]))
    .unwrap();
    assert_eq!(req.args, argv(&["prompts/a.prompt.md", "--json"]));
}

#[test]
fn parses_test_jit_flags() {
    let plan = parse(&["test", "--jit", "user_stories/calc.md", "--json"]);
    assert_eq!(plan.local, "runtime-check");
    assert_eq!(plan.options.get("--jit"), Some(&OptionValue::Flag));
    let req = jit_request_for_plan(&plan).unwrap();
    assert_eq!(req.command, JitCommand::Test);
    assert_eq!(req.args, argv(&["user_stories/calc.md", "--json"]));

    let req = jit_request_for_plan(&parse(&["test", "--jit", "--offline", "--json"])).unwrap();
    assert_eq!(req.args, argv(&["--offline", "--json"]));
    assert!(req.offline);
    assert!(
        !jit_request_for_plan(&parse(&["test", "--jit"]))
            .unwrap()
            .offline
    );

    let plan = parse(&["test", "--no-jit", "--files"]);
    assert_eq!(plan.options.get("--no-jit"), Some(&OptionValue::Flag));
    assert!(!plan.options.contains_key("--jit"));
}

#[test]
fn argument_guards_refuse_before_node() {
    for words in [
        &["jit", "invalidate"][..],
        &["jit", "invalidate", "prompts/a.prompt.md", "--all"][..],
        &["test", "--jit", "--no-jit"][..],
        &["test", "--jit", "--fresh"][..],
        &["test", "--jit", "--target", "code"][..],
        &["jit", "compile", "--provider", "codex", "--model", "gpt 5"][..],
        &[
            "jit",
            "compile",
            "--provider",
            "codex",
            "--model",
            "--dangerously-bypass-approvals-and-sandbox",
        ][..],
        &[
            "jit",
            "compile",
            "--provider",
            "codex",
            "--model",
            "sk-secret-token-123",
        ][..],
        &[
            "jit",
            "compile",
            "--provider",
            "codex",
            "--model",
            "models/../etc/passwd",
        ][..],
        &[
            "jit",
            "compile",
            "--provider",
            "codex",
            "--model",
            "unknown",
        ][..],
        &[
            "jit",
            "compile",
            "--provider",
            "codex",
            "--model",
            "C:/work/private/model",
        ][..],
        &[
            "jit",
            "compile",
            "--provider",
            "codex",
            "--effort",
            "unknown",
        ][..],
        &[
            "jit",
            "compile",
            "--provider",
            "codex",
            "--effort",
            "sk-secret123",
        ][..],
        &["jit", "compile", "--provider", "codex", "--effort", "-high"][..],
        &[
            "jit",
            "compile",
            "--provider",
            "codex",
            "--effort",
            "high\nlow",
        ][..],
    ] {
        assert!(jit_request_for_plan(&parse(words)).is_err(), "{words:?}");
    }
    // Blank compiler flag values are refused before Node at parse time.
    for blank_words in [
        &["jit", "compile", "--provider", "codex", "--model", "   "][..],
        &["jit", "compile", "--provider", "codex", "--effort", "   "][..],
    ] {
        let err = parse_argv(&argv(blank_words), |_| None).unwrap_err();
        assert_eq!(err.exit_code, 2, "{blank_words:?}");
    }
    // Unknown options and extra operands are refused by the parser.
    assert!(parse_argv(&argv(&["jit", "status", "--all"]), |_| None).is_err());
    assert!(parse_argv(&argv(&["jit", "compile", "a", "b"]), |_| None).is_err());
    // `pdd jit` alone shows help.
    assert_eq!(parse(&["jit"]).local, "help");
}

// ---- real subprocess tests ----

struct Sandbox {
    _dir: TempDir,
    root: PathBuf,
    repo: PathBuf,
    home: PathBuf,
    state: PathBuf,
    fake_bin: PathBuf,
    marker: PathBuf,
}

fn sandbox() -> Sandbox {
    let dir = tempdir().unwrap();
    let root = fs::canonicalize(dir.path()).unwrap();
    let repo = root.join("repo");
    let home = root.join("home");
    let state = root.join("state");
    let fake_bin = root.join("fake-bin");
    for d in [&repo, &home, &state, &fake_bin] {
        fs::create_dir_all(d).unwrap();
    }
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(repo.join("user_stories")).unwrap();
    fs::create_dir_all(repo.join("src")).unwrap();
    fs::write(
        repo.join("prompts/calc.prompt.md"),
        "# Calculator\n\nAdds two integers.\n",
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/calc.md"),
        "# Calc\n\nAs a developer, I want to add two integers so I get their sum.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n",
    )
    .unwrap();
    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "test@example.com"][..],
        &["config", "user.name", "Test User"][..],
        &["add", "-A"][..],
        &["commit", "-q", "-m", "init"][..],
    ] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(&repo)
            .status()
            .unwrap()
            .success());
    }
    let marker = root.join("node-calls.log");
    Sandbox {
        _dir: dir,
        root,
        repo,
        home,
        state,
        fake_bin,
        marker,
    }
}

const SECRET: &str = "ghp_abcdefghijklmnopqrstuvwxyz0123";

#[cfg(unix)]
fn write_executable(path: &Path, body: &str) {
    crate::test_executable::write_executable(path, body, 0o755);
}

/// A shell `node` that logs every call. For a bridge run it prints a JSON echo of what it got.
#[cfg(unix)]
fn install_fake_node(sb: &Sandbox, version: &str) {
    let script = format!(
        r#"#!/bin/sh
echo "$*" >> "{marker}"
if [ "$1" = "--version" ]; then echo "{version}"; exit 0; fi
if [ -z "${{PDD_RUNTIME_TOKEN+x}}" ]; then tok=absent; elif [ "$PDD_RUNTIME_TOKEN" = "$EXPECT_RUNTIME_TOKEN" ]; then tok=expected; else tok=other; fi
if [ -z "${{PDD_RUNTIME_URL+x}}" ]; then url=absent; else url="$PDD_RUNTIME_URL"; fi
printf '{{"argv":"%s","state":"%s","workspace":"%s","root":"%s","runtime":"%s","tok_state":"%s","client":"%s","cwd":"%s"}}\n' "$*" "$PDD_STATE_DIR" "$PDD_JIT_WORKSPACE" "$PDD_JIT_ROOT" "$url" "$tok" "$PDD_RUNTIME_CLIENT_PATH" "$(pwd -P)"
echo "progress {SECRET}" >&2
exit "${{STUB_EXIT:-0}}"
"#,
        marker = sb.marker.display()
    );
    write_executable(&sb.fake_bin.join("node"), &script);
}

fn base_env(sb: &Sandbox, path: &str) -> BTreeMap<String, String> {
    let mut env: BTreeMap<String, String> = std::env::vars()
        .filter(|(k, _)| {
            !k.starts_with("PDD_") && !matches!(k.as_str(), "GH_TOKEN" | "GITHUB_TOKEN")
        })
        .collect();
    env.insert("PATH".to_string(), path.to_string());
    env.insert("HOME".to_string(), sb.home.display().to_string());
    env.insert("PDD_STATE_DIR".to_string(), sb.state.display().to_string());
    env.insert("PDD_RUNTIME_CLIENT_NO_INSTALL".to_string(), "1".to_string());
    env.insert("PDD_RUNTIME_CLIENT_NO_BG_REFRESH".into(), "1".into());
    env
}

fn run_pdd(args: &[&str], cwd: &Path, env: &BTreeMap<String, String>) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(cwd)
        .env_clear()
        .envs(env)
        .output()
        .unwrap()
}

/// `first`, plus an isolated bin dir inside `sb.root` symlinking only basic system tools
/// (`git`, `sh`, etc.), so no global `/usr/bin/pdd` install on the host ever leaks onto PATH
/// and read-only directories like `/opt/hostedtoolcache/...` are never written to.
#[cfg(unix)]
fn path_with(sb: &Sandbox, first: &Path) -> String {
    use std::os::unix::fs::symlink;
    let sys_bin = sb.root.join("sys-bin");
    fs::create_dir_all(&sys_bin).expect("create isolated sys-bin");
    let mut search_dirs: Vec<PathBuf> = std::env::var_os("PATH")
        .map(|p| std::env::split_paths(&p).collect())
        .unwrap_or_default();
    for fallback in ["/usr/bin", "/bin", "/usr/local/bin"] {
        let p = PathBuf::from(fallback);
        if !search_dirs.contains(&p) {
            search_dirs.push(p);
        }
    }
    for tool in [
        "git", "sh", "env", "cat", "rm", "mkdir", "cp", "mv", "pwd", "dirname", "basename",
        "python3", "python",
    ] {
        let dst = sys_bin.join(tool);
        if dst.exists() {
            continue;
        }
        for dir in &search_dirs {
            let src = dir.join(tool);
            if src.is_file() {
                let _ = symlink(&src, &dst);
                break;
            }
        }
    }
    format!("{}:{}", first.display(), sys_bin.display())
}

#[cfg(not(unix))]
fn path_with(_sb: &Sandbox, first: &Path) -> String {
    format!("{}:/usr/bin:/bin", first.display())
}

#[cfg(unix)]
#[test]
fn ordinary_commands_never_start_node() {
    let sb = sandbox();
    install_fake_node(&sb, "v22.16.0");
    let env = base_env(&sb, &path_with(&sb, &sb.fake_bin));
    for args in [
        &["--version"][..],
        &["status", "--json"][..],
        &["lint"][..],
        &["owner", "prompts/calc.prompt.md"][..],
        &["test", "--help"][..],
        &["jit", "--help"][..],
    ] {
        let _ = run_pdd(args, &sb.repo, &env);
        assert!(
            !sb.marker.exists(),
            "pdd {args:?} started node: {:?}",
            fs::read_to_string(&sb.marker)
        );
    }
    // --no-jit gives the same answer as the default Check.
    let plain = run_pdd(&["test", "--files", "user_stories/calc.md"], &sb.repo, &env);
    let explicit = run_pdd(
        &["test", "--no-jit", "--files", "user_stories/calc.md"],
        &sb.repo,
        &env,
    );
    assert_eq!(plain.status.code(), explicit.status.code());
    assert_eq!(plain.stdout, explicit.stdout);
}

#[cfg(unix)]
#[test]
fn usage_errors_exit_2_without_node() {
    let sb = sandbox();
    install_fake_node(&sb, "v22.16.0");
    let env = base_env(&sb, &path_with(&sb, &sb.fake_bin));
    for args in [
        &["jit", "invalidate"][..],
        &["test", "--jit", "--no-jit"][..],
        &["test", "--jit", "--fresh"][..],
        &["test", "--offline"][..],
        &["test", "--no-jit", "--offline", "--files"][..],
    ] {
        let out = run_pdd(args, &sb.repo, &env);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(!sb.marker.exists(), "{args:?} started node");
    }
}

#[cfg(unix)]
#[test]
fn old_or_missing_node_exits_2_with_one_line() {
    let sb = sandbox();
    install_fake_node(&sb, "v18.0.0");
    let bridge = sb.root.join("bridge.mjs");
    fs::write(&bridge, "").unwrap();
    let mut env = base_env(&sb, &path_with(&sb, &sb.fake_bin));
    env.insert(
        "PDD_JIT_BRIDGE_PATH".to_string(),
        bridge.display().to_string(),
    );
    for args in [&["jit", "status"][..], &["test", "--jit"][..]] {
        let out = run_pdd(args, &sb.repo, &env);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert_eq!(
            String::from_utf8_lossy(&out.stderr),
            format!("{NODE_REQUIRED_MESSAGE}\n")
        );
        assert!(out.stdout.is_empty());
    }
    // Only the version probe ran; the bridge never started.
    let calls = fs::read_to_string(&sb.marker).unwrap();
    assert!(calls.lines().all(|l| l == "--version"), "{calls}");

    // Node 22.15.0 (below 22.16.0 floor) also exits 2 cleanly.
    install_fake_node(&sb, "v22.15.0");
    let out_22_15 = run_pdd(&["test", "--jit"], &sb.repo, &env);
    assert_eq!(out_22_15.status.code(), Some(2));
    assert_eq!(
        String::from_utf8_lossy(&out_22_15.stderr),
        format!("{NODE_REQUIRED_MESSAGE}\n")
    );

    // No node anywhere on PATH.
    let empty = sb.root.join("empty-bin");
    fs::create_dir_all(&empty).unwrap();
    env.insert("PATH".to_string(), empty.display().to_string());
    let out = run_pdd(&["jit", "compile", "--json"], &sb.repo, &env);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(
        String::from_utf8_lossy(&out.stderr),
        format!("{NODE_REQUIRED_MESSAGE}\n")
    );
}

#[cfg(unix)]
#[test]
fn missing_bridge_override_exits_2() {
    let sb = sandbox();
    install_fake_node(&sb, "v22.16.0");
    let mut env = base_env(&sb, &path_with(&sb, &sb.fake_bin));
    env.insert(
        "PDD_JIT_BRIDGE_PATH".to_string(),
        sb.root.join("nope/bridge.mjs").display().to_string(),
    );
    let out = run_pdd(&["jit", "status"], &sb.repo, &env);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(
        String::from_utf8_lossy(&out.stderr),
        "PDD_JIT_BRIDGE_PATH does not name a file.\n"
    );
}

#[cfg(unix)]
#[test]
fn fake_node_bridge_receives_argv_env_and_returns_exit_code() {
    let sb = sandbox();
    install_fake_node(&sb, "v22.16.0");
    let bridge = sb.root.join("stub-bridge.mjs");
    fs::write(&bridge, "").unwrap();
    let mut env = base_env(&sb, &path_with(&sb, &sb.fake_bin));
    env.insert(
        "PDD_JIT_BRIDGE_PATH".to_string(),
        bridge.display().to_string(),
    );
    env.insert(
        "PDD_RUNTIME_CLIENT_PATH".to_string(),
        "/opt/runtime-client".to_string(),
    );
    env.insert("STUB_EXIT".to_string(), "7".to_string());
    // An inherited path here must never reach the bridge as the workspace ID.
    env.insert(
        "PDD_JIT_WORKSPACE".to_string(),
        sb.repo.display().to_string(),
    );
    let sub = sb.repo.join("src");
    let out = run_pdd(&["jit", "invalidate", "--all", "--json"], &sub, &env);
    assert_eq!(out.status.code(), Some(7));
    let doc: Value = serde_json::from_slice(&out.stdout).expect("JSON stdout");
    assert_eq!(
        doc["argv"],
        format!(
            "{} invalidate --root {} --all --json",
            bridge.display(),
            sb.repo.display()
        )
    );
    assert_eq!(doc["state"], sb.state.display().to_string());
    assert_eq!(doc["workspace"], workspace_id_for(&sb.repo));
    assert!(doc["workspace"].as_str().unwrap().starts_with("repo-"));
    assert_eq!(doc["root"], sb.repo.display().to_string());
    assert_eq!(doc["runtime"], "https://runtime.promptdriven.ai");
    assert_eq!(doc["tok_state"], "absent");
    assert_eq!(doc["client"], "/opt/runtime-client");
    assert_eq!(doc["cwd"], sub.display().to_string());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("progress"));
    assert!(!stderr.contains(SECRET), "secret leaked: {stderr}");
}

fn real_node_dir() -> Option<PathBuf> {
    let env: BTreeMap<String, String> = std::env::vars().collect();
    match check_node(&env) {
        NodeCheck::Supported { path, .. } => path.parent().map(Path::to_path_buf),
        _ => None,
    }
}

#[test]
fn real_node_stub_bridge_round_trip() {
    let Some(node_dir) = real_node_dir() else {
        eprintln!("skipped: Node.js 22+ is not on PATH");
        return;
    };
    let sb = sandbox();
    let bridge = sb.root.join("stub-bridge.mjs");
    fs::write(
        &bridge,
        format!(
            r#"const [command, ...args] = process.argv.slice(2);
const pick = (k) => process.env[k] ?? null;
const doc = {{
  command, args, cwd: process.cwd(),
  env: {{
    PDD_STATE_DIR: pick('PDD_STATE_DIR'),
    PDD_RUNTIME_URL: pick('PDD_RUNTIME_URL'),
    PDD_JIT_WORKSPACE: pick('PDD_JIT_WORKSPACE'),
    PDD_JIT_ROOT: pick('PDD_JIT_ROOT'),
    PDD_RUNTIME_CLIENT_PATH: pick('PDD_RUNTIME_CLIENT_PATH'),
  }},
}};
if (args.includes('--json')) {{
  process.stdout.write(JSON.stringify(doc, null, 2) + '\n');
}} else {{
  process.stdout.write('Client JIT: 50% compiled, token={SECRET}\n');
}}
process.stderr.write('note {SECRET}\n');
process.exitCode = Number(process.env.STUB_EXIT ?? 0);
"#
        ),
    )
    .unwrap();
    let mut env = base_env(&sb, &path_with(&sb, &node_dir));
    env.insert(
        "PDD_JIT_BRIDGE_PATH".to_string(),
        bridge.display().to_string(),
    );
    env.insert(
        "PDD_RUNTIME_URL".to_string(),
        "http://127.0.0.1:9".to_string(),
    );

    // JSON passthrough, byte for byte, with argv and env.
    let out = run_pdd(
        &[
            "jit",
            "compile",
            "prompts/calc.prompt.md",
            "--operation",
            "add",
            "--force",
            "--provider",
            "claude",
            "--json",
        ],
        &sb.repo,
        &env,
    );
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let doc: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(doc["command"], "compile");
    assert_eq!(
        doc["args"],
        serde_json::json!([
            "--root",
            sb.repo.display().to_string(),
            "prompts/calc.prompt.md",
            "--operation",
            "add",
            "--force",
            "--provider",
            "claude",
            "--json"
        ])
    );
    assert_eq!(doc["env"]["PDD_STATE_DIR"], sb.state.display().to_string());
    assert_eq!(doc["env"]["PDD_RUNTIME_URL"], "http://127.0.0.1:9");
    assert_eq!(doc["env"]["PDD_JIT_WORKSPACE"], workspace_id_for(&sb.repo));
    assert_eq!(doc["env"]["PDD_JIT_ROOT"], sb.repo.display().to_string());
    assert_eq!(doc["env"]["PDD_RUNTIME_CLIENT_PATH"], Value::Null);
    let pretty = format!("{}\n", serde_json::to_string_pretty(&doc).unwrap());
    assert_eq!(String::from_utf8_lossy(&out.stdout), pretty);
    assert!(!String::from_utf8_lossy(&out.stderr).contains(SECRET));

    // pdd test --jit delegates with Stories; exit code passes through.
    env.insert("STUB_EXIT".to_string(), "3".to_string());
    // From a subfolder: the root is still the Git root.
    let out = run_pdd(
        &["test", "--jit", "user_stories/calc.md", "--json"],
        &sb.repo.join("src"),
        &env,
    );
    assert_eq!(out.status.code(), Some(3));
    let doc: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(doc["command"], "test");
    assert_eq!(
        doc["args"],
        serde_json::json!([
            "--root",
            sb.repo.display().to_string(),
            "user_stories/calc.md",
            "--json"
        ])
    );

    // Human output is redacted line by line.
    env.insert("STUB_EXIT".to_string(), "0".to_string());
    let out = run_pdd(&["jit", "status"], &sb.repo, &env);
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.starts_with("Client JIT: 50% compiled"), "{stdout}");
    assert!(!stdout.contains(SECRET), "{stdout}");
    assert!(!String::from_utf8_lossy(&out.stderr).contains(SECRET));
}

const RUNTIME_TOKEN: &str = "pdd_test_runtime_token_value_42";

#[cfg(unix)]
fn jit_test_run(
    sb: &Sandbox,
    args: &[&str],
    extra: &[(&str, &str)],
) -> (Option<i32>, Value, String) {
    let bridge = sb.root.join("stub-bridge.mjs");
    fs::write(&bridge, "").unwrap();
    let mut env = base_env(sb, &path_with(sb, &sb.fake_bin));
    env.insert(
        "PDD_JIT_BRIDGE_PATH".to_string(),
        bridge.display().to_string(),
    );
    env.insert(
        "EXPECT_RUNTIME_TOKEN".to_string(),
        RUNTIME_TOKEN.to_string(),
    );
    for (k, v) in extra {
        env.insert((*k).to_string(), (*v).to_string());
    }
    let out = run_pdd(args, &sb.repo, &env);
    let doc: Value = serde_json::from_slice(&out.stdout).expect("JSON stdout");
    let all = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(!all.contains(RUNTIME_TOKEN), "token leaked: {all}");
    assert!(!doc["argv"].as_str().unwrap().contains(RUNTIME_TOKEN));
    (out.status.code(), doc, all)
}

#[cfg(unix)]
#[test]
fn hosted_check_gets_runtime_url_and_token_offline_gets_neither() {
    let sb = sandbox();
    install_fake_node(&sb, "v22.16.0");
    let repo = sb.repo.display().to_string();

    // Hosted: an explicit PDD_RUNTIME_TOKEN and the runtime URL reach the bridge.
    let (code, doc, _) = jit_test_run(
        &sb,
        &["test", "--jit", "user_stories/calc.md", "--json"],
        &[
            ("PDD_RUNTIME_TOKEN", RUNTIME_TOKEN),
            ("PDD_RUNTIME_URL", "http://127.0.0.1:9"),
        ],
    );
    assert_eq!(code, Some(0));
    assert_eq!(doc["tok_state"], "expected");
    assert_eq!(doc["runtime"], "http://127.0.0.1:9");
    assert!(doc["argv"]
        .as_str()
        .unwrap()
        .ends_with(&format!("test --root {repo} user_stories/calc.md --json")));

    // Hosted with only GH_TOKEN: pdd passes the GitHub token as PDD_RUNTIME_TOKEN.
    let (_, doc, _) = jit_test_run(
        &sb,
        &["test", "--jit", "--json"],
        &[("GH_TOKEN", RUNTIME_TOKEN)],
    );
    assert_eq!(doc["tok_state"], "expected");
    assert_eq!(doc["runtime"], "https://runtime.promptdriven.ai");

    // Offline: --offline is forwarded; no token and no runtime URL, even inherited ones.
    let (code, doc, _) = jit_test_run(
        &sb,
        &["test", "--jit", "--offline", "--json"],
        &[
            ("PDD_RUNTIME_TOKEN", RUNTIME_TOKEN),
            ("GH_TOKEN", RUNTIME_TOKEN),
            ("PDD_RUNTIME_URL", "http://127.0.0.1:9"),
        ],
    );
    assert_eq!(code, Some(0));
    assert_eq!(doc["tok_state"], "absent");
    assert_eq!(doc["runtime"], "absent");
    assert!(doc["argv"]
        .as_str()
        .unwrap()
        .ends_with(&format!("test --root {repo} --offline --json")));

    // Offline ignores an invalid runtime URL, because it never uses one.
    let (code, doc, _) = jit_test_run(
        &sb,
        &["test", "--jit", "--offline", "--json"],
        &[("PDD_RUNTIME_URL", "ftp://bad")],
    );
    assert_eq!(code, Some(0));
    assert_eq!(doc["runtime"], "absent");

    // Local commands never get the token.
    let (_, doc, _) = jit_test_run(
        &sb,
        &["jit", "status", "--json"],
        &[("PDD_RUNTIME_TOKEN", RUNTIME_TOKEN)],
    );
    assert_eq!(doc["tok_state"], "absent");
}

#[cfg(unix)]
#[test]
fn standalone_binary_runs_short_json_jit_and_plain_bridge_with_first_run_install() {
    let Some(node_dir) = real_node_dir() else {
        eprintln!("skipped: Node.js 22+ is not on PATH");
        return;
    };
    let sb = sandbox();

    // Add a real PDD Short-JSON scenario (no schema_version, criteria, or initial_world).
    fs::create_dir_all(sb.repo.join("tests")).unwrap();
    let short_scenario_path = sb.repo.join("tests/calc.json");
    let short_scenario_raw = serde_json::json!({
        "story_path": "user_stories/calc.md",
        "entry_path": "prompts/calc.prompt.md",
        "steps": [
            {
                "step_id": "s1",
                "operation": "add",
                "input": { "a": 2, "b": 3 },
                "checks": [
                    ["AC1", "result", "/sum", "==", 5]
                ]
            }
        ]
    });
    let short_scenario_text = serde_json::to_string_pretty(&short_scenario_raw).unwrap() + "\n";
    fs::write(&short_scenario_path, &short_scenario_text).unwrap();
    for args in [
        &["add", "-A"][..],
        &["commit", "-q", "-m", "add short json"][..],
    ] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(&sb.repo)
            .status()
            .unwrap()
            .success());
    }

    // Copy the compiled pdd binary into an isolated standalone folder with no sibling runtime-jit/.
    let standalone_dir = sb.root.join("standalone-install/bin");
    fs::create_dir_all(&standalone_dir).unwrap();
    let standalone_bin = standalone_dir.join("pdd");
    fs::copy(env!("CARGO_BIN_EXE_pdd"), &standalone_bin).unwrap();

    // Fake npm that installs a stub @promptdriven/runtime-client verifying compiled v1 overlay.
    let npm_marker = sb.root.join("npm-installed.log");
    let fake_npm = sb.fake_bin.join("npm");
    write_executable(
        &fake_npm,
        &format!(
            r#"#!/bin/sh
if [ "$1" = view ]; then echo '["2.6.0"]'; exit 0; fi
echo "$*" >> "{marker}"
prefix=""
while [ $# -gt 0 ]; do
  if [ "$1" = "--prefix" ]; then
    prefix="$2"
    shift 2
  else
    shift
  fi
done
dest="$prefix/node_modules/@promptdriven/runtime-client"
mkdir -p "$dest/src/runtime"
cat > "$dest/package.json" <<'EOF'
{{"name":"@promptdriven/runtime-client","version":"2.6.0","type":"module","exports":{{".":"./src/index.mjs"}}}}
EOF
cat > "$dest/src/index.mjs" <<'EOF'
export * from './runtime/index.mjs';
EOF
cat > "$dest/src/runtime/client-jit-entrypoints.mjs" <<'EOF'
export const ok = true;
EOF
cat > "$dest/src/runtime/artifact-inventory.mjs" <<'EOF'
export function createArtifactInventory() {{
  return {{
    async pin() {{ return null; }},
    async release() {{}},
    load() {{ return null; }},
    async compile() {{ return {{ status: 'ready' }}; }},
  }};
}}
EOF
cat > "$dest/src/runtime/local-module-host.mjs" <<'EOF'
export const SIM_AST_ABI = 'prompt-runtime.sim-ast.v1';
export async function executeArtifact() {{ return {{ status: 'returned', result: null }}; }}
EOF
cat > "$dest/src/runtime/client-jit.mjs" <<'EOF'
export function semanticDigest() {{ return '0'.repeat(64); }}
export function scenarioDigest() {{ return '1'.repeat(64); }}
EOF
cat > "$dest/src/runtime/client-jit-root.mjs" <<'EOF'
export function createClientRoot() {{
  return {{ async check() {{ return {{ state: 'passed', steps: [] }}; }} }};
}}
EOF
cat > "$dest/src/runtime/index.mjs" <<'EOF'
import {{ readFileSync, lstatSync }} from 'node:fs';
import {{ join }} from 'node:path';

export async function runCheck(input, ports) {{
  const scenarioPath = join(input.cwd, 'tests', 'calc.json');
  const st = lstatSync(scenarioPath);
  if (!st.isFile()) {{
    ports.stderr.write('scenario not a file\n');
    return 4;
  }}
  const parsed = JSON.parse(readFileSync(scenarioPath, 'utf8'));
  if (parsed.schema_version !== 'prompt-runtime.program-scenario.v1' ||
      !Array.isArray(parsed.criteria) || parsed.criteria.length !== 1 ||
      !parsed.initial_world || typeof parsed.initial_world !== 'object' ||
      parsed.steps?.[0]?.checks?.[0]?.op !== 'equals' ||
      parsed.steps?.[0]?.checks?.[0]?.value !== 5) {{
    ports.stderr.write('The test has no schema_version, criteria, initial_world\n');
    return 4;
  }}
  const report = {{
    schema_version: 'pdd-runtime.check-result.v1',
    ok: true,
    rows: [{{ test: 'tests/calc.json', story: 'user_stories/calc.md', state: 'passed' }}],
  }};
  ports.stdout.write(JSON.stringify(report) + '\n');
  return 0;
}}

export async function runJobs(_input, ports) {{
  ports.stdout.write('standalone-jobs-ok\n');
  return 0;
}}
EOF
exit 0
"#,
            marker = npm_marker.display()
        ),
    );

    // Isolate `node` in its own bin dir so local runs (where `node` may live in `/usr/bin`)
    // match GitHub Actions (`actions/setup-node` in `/opt/hostedtoolcache`) with zero host PATH leakage.
    let isolated_node = sb.root.join("node-bin");
    fs::create_dir_all(&isolated_node).unwrap();
    #[cfg(unix)]
    {
        let _ = std::os::unix::fs::symlink(node_dir.join("node"), isolated_node.join("node"));
    }
    let mut env = base_env(
        &sb,
        &format!(
            "{}:{}",
            sb.fake_bin.display(),
            path_with(&sb, &isolated_node)
        ),
    );
    // Allow first-run auto-install and do NOT set PDD_JIT_BRIDGE_PATH or PDD_PACKAGE_ROOT.
    env.remove("PDD_RUNTIME_CLIENT_NO_INSTALL");
    env.insert("PDD_RUNTIME_TOKEN".to_string(), RUNTIME_TOKEN.to_string());
    env.insert(
        "PDD_RUNTIME_URL".to_string(),
        "http://127.0.0.1:9".to_string(),
    );

    // 1. Standalone `pdd test --jit --json` materializes embedded bridge, auto-installs
    //    @promptdriven/runtime-client on first run, and serves compiled v1 Short-JSON overlay.
    //    Retry briefly on Linux ETXTBSY (Text file busy) if a sibling test thread forked while
    //    `standalone_bin` was being copied above.
    let out = {
        let mut attempt = 0;
        loop {
            let res = Command::new(&standalone_bin)
                .args(["test", "--jit", "--json"])
                .current_dir(&sb.repo)
                .env_clear()
                .envs(&env)
                .output();
            match res {
                Ok(output) => break output,
                Err(err)
                    if err.kind() == std::io::ErrorKind::ExecutableFileBusy && attempt < 10 =>
                {
                    attempt += 1;
                    std::thread::sleep(std::time::Duration::from_millis(25));
                }
                Err(err) => panic!("failed to run standalone_bin: {err}"),
            }
        }
    };
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let doc: Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(doc["ok"], Value::Bool(true));
    assert_eq!(doc["rows"][0]["state"], "passed");
    assert!(
        npm_marker.exists(),
        "expected first-run auto-install via npm"
    );
    assert!(sb
        .home
        .join(".pdd/runtime-client/runners")
        .join(pdd_runtime::runners::embedded_runners_digest())
        .join("bridge.mjs")
        .is_file());
    // Authored Short-JSON file on disk remains completely untouched (read-only overlay).
    assert_eq!(
        fs::read_to_string(&short_scenario_path).unwrap(),
        short_scenario_text
    );

    // 2. Standalone `pdd jobs` uses embedded runtime-runner.mjs + managed runtime-client.
    let jobs_out = Command::new(&standalone_bin)
        .args(["jobs"])
        .current_dir(&sb.repo)
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(
        jobs_out.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&jobs_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&jobs_out.stdout).trim(),
        "standalone-jobs-ok"
    );

    // 3. Explicit PDD_RUNTIME_RUNNER_PATH override remains fail-closed even with embedded fallback.
    let mut bad_env = env.clone();
    bad_env.insert(
        "PDD_RUNTIME_RUNNER_PATH".to_string(),
        sb.root
            .join("missing/runtime-runner.mjs")
            .display()
            .to_string(),
    );
    let fail_out = Command::new(&standalone_bin)
        .args(["jobs"])
        .current_dir(&sb.repo)
        .env_clear()
        .envs(&bad_env)
        .output()
        .unwrap();
    assert_eq!(fail_out.status.code(), Some(5));
    assert!(
        String::from_utf8_lossy(&fail_out.stderr)
            .contains("PDD_RUNTIME_RUNNER_PATH does not name a file."),
        "stderr: {}",
        String::from_utf8_lossy(&fail_out.stderr)
    );
}

#[cfg(unix)]
mod runtime_client_refresh {
    use std::fs;
    use std::path::Path;
    use std::process::Command;
    use std::time::{Duration, Instant};

    fn wait_until(done: impl Fn() -> bool) {
        let deadline = Instant::now() + Duration::from_secs(10);
        while !done() {
            assert!(
                Instant::now() < deadline,
                "background worker did not finish"
            );
            std::thread::sleep(Duration::from_millis(20));
        }
    }

    fn setup(root: &Path) -> Command {
        let pkg = root.join("current/node_modules/@promptdriven/runtime-client");
        fs::create_dir_all(pkg.join("src/runtime")).unwrap();
        fs::write(
            pkg.join("package.json"),
            r#"{"name":"@promptdriven/runtime-client","version":"2.2.0"}"#,
        )
        .unwrap();
        fs::write(pkg.join("src/index.mjs"), "").unwrap();
        fs::write(pkg.join("src/runtime/index.mjs"), "").unwrap();
        fs::write(root.join("runner.mjs"), "console.log('ok')").unwrap();
        let npm = root.join("npm");
        super::write_executable(
            &npm,
            r#"#!/bin/sh
set -eu
cd "$PDD_RUNTIME_CLIENT_HOME"
echo "$*" >> calls
if [ "$1" = view ]; then
  echo "registry warning" >&2
  if [ -e offline ]; then touch failed; exit 1; fi
  for i in $(seq 1 200); do
    if [ -f release ]; then
      touch probed
      echo '["2.9.0","3.0.0","2.10.0","2.11.0-beta.1"]'
      exit 0
    fi
    sleep 0.05
  done
  touch timed-out
  exit 1
fi
test "$1" = install
while [ "$1" != --prefix ]; do shift; done
test "$3" = @promptdriven/runtime-client@2.10.0
cp -R current/node_modules "$2/"
echo '{"name":"@promptdriven/runtime-client","version":"2.10.0"}' > "$2/node_modules/@promptdriven/runtime-client/package.json"
"#,
        );
        // Keep ancestor discovery away from the workspace's bundled client.
        let standalone = root.join("pdd");
        fs::hard_link(env!("CARGO_BIN_EXE_pdd"), &standalone)
            .or_else(|_| fs::copy(env!("CARGO_BIN_EXE_pdd"), &standalone).map(|_| ()))
            .unwrap();
        let mut cmd = Command::new(standalone);
        cmd.arg("test")
            .current_dir(root)
            .env_clear()
            .env("HOME", root)
            .env("PATH", std::env::var_os("PATH").unwrap())
            .env("PDD_RUNTIME_CLIENT_HOME", root)
            .env("PDD_NPM_BIN", npm)
            .env("PDD_RUNTIME_RUNNER_PATH", root.join("runner.mjs"));
        cmd
    }

    fn hosted_test(cmd: &mut Command) {
        let out = cmd.output().unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.stdout, b"ok\n");
        assert!(
            out.stderr.is_empty(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    #[test]
    fn cached_hosted_command_returns_before_npm_and_installs_once() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let mut cmd = setup(root);
        let marker = root.join("last-npm-check");
        hosted_test(cmd.env("PDD_RUNTIME_CLIENT_NO_BG_REFRESH", "1"));
        assert!(!marker.exists() && !root.join("calls").exists());
        hosted_test(cmd.env_remove("PDD_RUNTIME_CLIENT_NO_BG_REFRESH"));
        let stamp = fs::read_to_string(&marker).unwrap();
        assert!(stamp.parse::<u64>().is_ok());
        wait_until(|| root.join("calls").exists());
        hosted_test(&mut cmd);
        assert!(!root.join("timed-out").exists());
        assert_eq!(fs::read_to_string(&marker).unwrap(), stamp);
        // A concurrent header refresh owns the shared lock while the probe returns.
        let lock = root.join("refresh.lock");
        fs::write(
            &lock,
            format!(r#"{{"pid":{},"at":1700000000000}}"#, std::process::id()),
        )
        .unwrap();
        fs::write(root.join("release"), "").unwrap();
        wait_until(|| root.join("probed").exists());
        std::thread::sleep(Duration::from_millis(100));
        assert_eq!(
            fs::read_to_string(root.join("calls"))
                .unwrap()
                .lines()
                .count(),
            1
        );
        fs::remove_file(lock).unwrap();
        let package = root.join("current/node_modules/@promptdriven/runtime-client/package.json");
        wait_until(|| fs::read_to_string(&package).is_ok_and(|s| s.contains("2.10.0")));
        let calls = fs::read_to_string(root.join("calls")).unwrap();
        assert_eq!(calls.lines().count(), 2);
        assert!(calls.starts_with("view @promptdriven/runtime-client versions --json\ninstall "));
    }

    #[test]
    fn offline_and_bad_markers_are_silent() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let mut cmd = setup(root);
        let marker = root.join("last-npm-check");
        fs::create_dir(&marker).unwrap();
        hosted_test(&mut cmd);
        assert!(!root.join("calls").exists());
        fs::remove_dir(&marker).unwrap();
        fs::write(root.join("offline"), "").unwrap();
        for stale in ["1", "bad", "18446744073709551615"] {
            fs::write(&marker, stale).unwrap();
            hosted_test(&mut cmd);
            wait_until(|| root.join("failed").exists());
            fs::remove_file(root.join("failed")).unwrap();
            assert_ne!(fs::read_to_string(&marker).unwrap(), stale);
            hosted_test(&mut cmd);
        }
        assert_eq!(
            fs::read_to_string(root.join("calls"))
                .unwrap()
                .lines()
                .count(),
            3
        );
    }
}

#[cfg(unix)]
mod story_bridge {
    use serde_json::{json, Value};
    use std::{
        fs,
        io::Write,
        path::Path,
        process::{Command, Stdio},
    };

    fn write(root: &Path, path: &str, text: &str) {
        let file = root.join(path);
        fs::create_dir_all(file.parent().unwrap()).unwrap();
        fs::write(file, text).unwrap();
    }

    fn project() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        write(
            root,
            "prompts/page.prompt.md",
            "# Page\n\n### `render`\n\nRender the label.\n",
        );
        write(
            root,
            "user_stories/page.md",
            "# Page\n\n## Acceptance criteria\n\n1. **label** Show red.\n",
        );
        write(
            root,
            "tests/page.json",
            &json!({"entry_path":"prompts/page.prompt.md","steps":[{"id":"open","op":"render","input":{},"checks":{"label":[["html_text","span#label","=","red"]]}}]}).to_string(),
        );
        write(
            root,
            "client/package.json",
            r#"{"name":"@promptdriven/runtime-client","version":"2.2.0","type":"module"}"#,
        );
        write(
            root,
            "client/src/runtime/index.mjs",
            "export const version = 'fake';",
        );
        write(
            root,
            "client/src/index.mjs",
            "export * from './runtime/index.mjs';",
        );
        for args in [["init", "-q"], ["add", "."]] {
            assert!(Command::new("git")
                .args(args)
                .current_dir(root)
                .status()
                .unwrap()
                .success());
        }
        dir
    }

    fn cli(root: &Path) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
        cmd.current_dir(root)
            .env("HOME", root)
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PDD_RUNTIME_RUNNER_PATH", root.join("runner.mjs"))
            .env("PDD_RUNTIME_CLIENT_PATH", root.join("client"));
        cmd
    }

    #[test]
    fn check_keeps_stdin_redacts_buffered_text_and_reports_html_failures() {
        let dir = project();
        let root = dir.path();
        write(
            root,
            "runner.mjs",
            r#"import fs from 'node:fs';
const payload = JSON.parse(fs.readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD), 'utf8'));
if (fs.readFileSync(0,'utf8') !== 'human input') process.exit(43);
if (!payload.report_story_results) process.exit(44);
const row = {test:'tests/page.json',state:'failed',checks:{total:1,passed:0},
  failed_checks:[{step_id:'open',criterion_id:'label',target:'html_text',path:'span#label'}]};
console.error('pdd: internal Story results ' + JSON.stringify([row]));
console.log(payload.options['--json'] ? '{}' : 'visible ghp_' + 'a'.repeat(36));
process.exitCode=1;
"#,
        );
        for json_mode in [false, true] {
            let mut cmd = cli(root);
            cmd.arg("test");
            if json_mode {
                cmd.arg("--json");
            }
            let mut child = cmd
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child
                .stdin
                .take()
                .unwrap()
                .write_all(b"human input")
                .unwrap();
            let output = child.wait_with_output().unwrap();
            assert_eq!(output.status.code(), Some(1), "{output:?}");
            let text = String::from_utf8(output.stdout).unwrap();
            if json_mode {
                let doc: Value = serde_json::from_str(&text).unwrap();
                assert_eq!(doc["stories"][0]["criteria"]["label"], "failed", "{text}");
            } else {
                assert!(text.contains("visible") && !text.contains("ghp_"), "{text}");
            }
        }
    }

    #[test]
    fn mcp_snapshot_includes_new_uncovered_criteria() {
        let dir = project();
        let root = dir.path();
        write(
            root,
            "user_stories/page.md",
            "# Page\n\n## Acceptance criteria\n\n1. **label** Show red.\n2. **other** Show blue.\n",
        );
        let out = cli(root)
            .arg("mcp")
            .env("PDD_INTERNAL_MCP_SNAPSHOT", "1")
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        let map: Value = serde_json::from_slice(&out.stdout).unwrap();
        let key = root.canonicalize().unwrap().join("tests/page.json");
        let doc: Value =
            serde_json::from_str(map[key.to_str().unwrap()].as_str().unwrap()).unwrap();
        assert_eq!(doc["criteria"][1]["text"], "**other** Show blue.");
    }
}

#[cfg(unix)]
#[test]
fn bare_model_preserves_promotion_while_strict_compiler_routes_to_client_jit() {
    let sb = sandbox();
    install_fake_node(&sb, "v22.16.0");
    // Provision an identical PDD_PACKAGE_ROOT containing runtime-jit/bridge.mjs WITHOUT setting
    // PDD_JIT_BRIDGE_PATH so routing is determined solely by CLI flags.
    let pkg_root = sb.root.join("pkg-root");
    fs::create_dir_all(pkg_root.join("runtime-jit")).unwrap();
    fs::write(
        pkg_root.join("runtime-jit/bridge.mjs"),
        "// stub
",
    )
    .unwrap();
    let path = path_with(&sb, &sb.fake_bin);
    let mut shared_env = base_env(&sb, &path);
    shared_env.insert(
        "PDD_PACKAGE_ROOT".to_string(),
        pkg_root.display().to_string(),
    );

    // 1. With --strict-compiler under shared_env -> routes directly to Client JIT Node bridge.
    let out_strict = run_pdd(
        &[
            "jit",
            "compile",
            "prompts/calc.prompt.md",
            "--model",
            "gpt-5.4",
            "--effort",
            "high",
            "--strict-compiler",
            "--json",
        ],
        &sb.repo,
        &shared_env,
    );
    assert_eq!(
        out_strict.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&out_strict.stderr)
    );
    let echoed: Value = serde_json::from_slice(&out_strict.stdout).unwrap();
    let argv_str = echoed["argv"].as_str().unwrap();
    assert!(argv_str.contains("--model gpt-5.4"), "argv={argv_str}");
    assert!(argv_str.contains("--effort high"), "argv={argv_str}");
    assert!(argv_str.contains("--strict-compiler"), "argv={argv_str}");

    // 2. Under the EXACT SAME shared_env, bare --model (no Client JIT flag) routes to Code-Space
    // promotion instead of starting Node (fails promotion gate, never invokes fake node).
    let _ = fs::remove_file(&sb.marker);
    let out_bare = run_pdd(
        &[
            "jit",
            "compile",
            "prompts/calc.prompt.md",
            "--model",
            "gpt-5.4",
            "--json",
        ],
        &sb.repo,
        &shared_env,
    );
    assert!(
        !sb.marker.exists(),
        "bare --model must route to Code-Space promotion and never invoke Client JIT node; stdout={} stderr={}",
        String::from_utf8_lossy(&out_bare.stdout),
        String::from_utf8_lossy(&out_bare.stderr),
    );
    assert_ne!(
        out_bare.status.code(),
        Some(0),
        "bare --model should execute promotion handler and require workspace trust"
    );
}
