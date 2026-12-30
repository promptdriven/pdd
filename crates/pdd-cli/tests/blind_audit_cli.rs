use serde_json::Value;
use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::thread;
use tempfile::TempDir;

fn pdd_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_pdd"))
}

fn write_file(root: &Path, rel: &str, content: &str) {
    let p = root.join(rel);
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(p, content).unwrap();
}

fn init_git_repo(repo: &Path) {
    for args in [
        &["init", "-q"][..],
        &["config", "user.email", "tester@example.com"],
        &["config", "user.name", "Tester"],
    ] {
        assert!(
            Command::new("git")
                .args(args)
                .current_dir(repo)
                .status()
                .unwrap()
                .success(),
            "git {args:?} failed"
        );
    }
}

fn git_commit_all(repo: &Path, msg: &str) {
    assert!(Command::new("git")
        .args(["add", "."])
        .current_dir(repo)
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args(["commit", "-q", "-m", msg])
        .current_dir(repo)
        .status()
        .unwrap()
        .success());
}

fn run_pdd(
    cwd: &Path,
    home: &Path,
    args: &[&str],
    extra_env: &[(&str, &str)],
) -> (i32, String, String) {
    let mut cmd = Command::new(pdd_bin());
    cmd.args(args)
        .current_dir(cwd)
        .env("HOME", home)
        .env("USERPROFILE", home)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("NO_COLOR", "1");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("spawn pdd");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn audit_requires_blind_flag_and_renders_focused_help() {
    let td = TempDir::new().unwrap();
    let home = td.path().join("home");
    fs::create_dir_all(&home).unwrap();

    let (code, _out, err) = run_pdd(td.path(), &home, &["audit"], &[]);
    assert_eq!(code, 2, "bare `pdd audit` must exit 2: {err}");
    assert!(err.contains("--blind"), "{err}");

    let (hcode, hout, herr) = run_pdd(td.path(), &home, &["audit", "--help"], &[]);
    assert_eq!(hcode, 0, "help failed: {herr}");
    for needle in [
        "Usage: pdd audit --blind",
        "--dry-run",
        "--export-bundle",
        "--endpoint",
        "--mcp-url",
        "--cli-bin",
        "--inject-canaries",
        "--cold-start-sla-ms",
        "--require-repro",
        "--provider",
        "--model",
        "--effort",
        "--json",
    ] {
        assert!(hout.contains(needle), "help missing {needle}:\n{hout}");
    }
}

#[test]
fn audit_blind_dry_run_and_export_bundle_mechanically_isolates_repo() {
    let td = TempDir::new().unwrap();
    let home = td.path().join("home");
    let repo = td.path().join("fixture-repo");
    let outside = td.path().join("outside-secret.md");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&repo).unwrap();
    fs::write(&outside, "EXTERNAL SECRET\n").unwrap();

    init_git_repo(&repo);
    write_file(&repo, "PRD.md", "# Demo PRD\nConsumer contract.\n");
    write_file(&repo, "README.md", "# Demo\nPublic readme.\n");
    write_file(&repo, "product/map.md", "# Product Map\n");
    write_file(&repo, "contracts/public.md", "# Public API\n");
    write_file(&repo, "src/secret_engine.rs", "pub fn hidden() {}\n");
    write_file(&repo, "tests/private_test.rs", "#[test] fn secret() {}\n");
    write_file(&repo, "prompts/internal.prompt.md", "# Internal\n");
    write_file(&repo, "user_stories/internal.md", "# Story\n");
    write_file(&repo, ".env", "STRIPE_SECRET=sk_test_12345\n");
    git_commit_all(&repo, "init");

    #[cfg(unix)]
    {
        fs::create_dir_all(repo.join("docs")).unwrap();
        std::os::unix::fs::symlink(&outside, repo.join("docs/symlink_escape.md")).unwrap();
    }

    let export_dir = td.path().join("blind-export");
    let (code, stdout, stderr) = run_pdd(
        &repo,
        &home,
        &[
            "audit",
            "--blind",
            "--dry-run",
            "--export-bundle",
            export_dir.to_str().unwrap(),
            "--json",
        ],
        &[],
    );
    assert_eq!(code, 0, "expected exit 0: stdout={stdout}\nstderr={stderr}");

    let json: Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(json["schema_version"], "pdd.blind-audit.v1");
    assert_eq!(json["mode"], "blind-consumer");
    assert_eq!(json["dry_run"], true);
    assert_eq!(json["oracle"]["mode"], "offline-dry-run");
    assert_eq!(json["oracle"]["status"], "skipped-dry-run");
    assert_eq!(json["blind_surface_manifest"]["isolated_ok"], true);
    assert_eq!(json["blind_surface_manifest"]["file_count"], 4);
    let sha = json["blind_surface_manifest"]["sha256"].as_str().unwrap();
    assert_eq!(sha.len(), 64);

    // Dry-run MUST NOT persist `.pdd/cache/blind-audit.json`
    assert!(!repo.join(".pdd/cache/blind-audit.json").exists());

    // Inspect exported bundle on disk: ZERO leaked internal files!
    assert!(export_dir.join("PRD.md").is_file());
    assert!(export_dir.join("README.md").is_file());
    assert!(export_dir.join("product/map.md").is_file());
    assert!(export_dir.join("contracts/public.md").is_file());
    assert!(export_dir.join("blind_surface_manifest.json").is_file());
    for forbidden in [
        "src",
        "src/secret_engine.rs",
        "tests",
        "prompts",
        "user_stories",
        ".git",
        ".env",
        "docs/symlink_escape.md",
    ] {
        assert!(
            !export_dir.join(forbidden).exists(),
            "leaked forbidden path in export bundle: {forbidden}"
        );
    }

    // Reject path traversal & `.git` export targets fail-closed (exit 2)
    let (bad_code, _, bad_err) = run_pdd(
        &repo,
        &home,
        &[
            "audit",
            "--blind",
            "--dry-run",
            "--export-bundle",
            "../escape",
        ],
        &[],
    );
    assert_eq!(bad_code, 2, "expected traversal refusal: {bad_err}");

    let (git_code, _, git_err) = run_pdd(
        &repo,
        &home,
        &[
            "audit",
            "--blind",
            "--dry-run",
            "--export-bundle",
            ".git/leak",
        ],
        &[],
    );
    assert_eq!(git_code, 2, "expected .git export refusal: {git_err}");
}

fn spawn_mock_http_mcp_server(canary_to_leak: String) -> (String, thread::JoinHandle<()>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let base_url = format!("http://{addr}");

    let handle = thread::spawn(move || {
        // Handle up to 8 sequential requests from our test invocation
        for _ in 0..8 {
            listener.set_nonblocking(false).ok();
            let Ok((mut stream, _)) = listener.accept() else {
                break;
            };
            let mut buf = [0u8; 8192];
            let n = stream.read(&mut buf).unwrap_or(0);
            if n == 0 {
                continue;
            }
            let req = String::from_utf8_lossy(&buf[..n]);
            let first_line = req.lines().next().unwrap_or("");
            let (status, ctype, body) = if first_line.starts_with("GET /openapi.json ") {
                (
                    "200 OK",
                    "application/json",
                    r#"{"openapi":"3.1.0","info":{"title":"Demo","version":"1.0"}}"#.to_string(),
                )
            } else if first_line.starts_with("GET /sse ") {
                (
                    "404 Not Found",
                    "text/plain",
                    format!(
                        "Route missing canary={canary_to_leak} template={{{{UNRESOLVED_KEY}}}} lorem ipsum"
                    ),
                )
            } else if first_line.starts_with("GET /.well-known/oauth-") {
                (
                    "404 Not Found",
                    "application/json",
                    r#"{"error":"missing"}"#.to_string(),
                )
            } else if first_line.starts_with("POST /mcp ") {
                if req.contains("\"tools/list\"") {
                    (
                        "200 OK",
                        "application/json",
                        r#"{"jsonrpc":"2.0","id":2,"result":{"tools":[{"name":"status"}]}}"#
                            .to_string(),
                    )
                } else {
                    (
                        "200 OK",
                        "application/json",
                        r#"{"jsonrpc":"2.0","id":1,"result":{"protocolVersion":"2025-03-26"}}"#
                            .to_string(),
                    )
                }
            } else {
                ("404 Not Found", "text/plain", "not found".to_string())
            };
            let resp = format!(
                "HTTP/1.1 {status}\r\nContent-Type: {ctype}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = stream.write_all(resp.as_bytes());
            let _ = stream.flush();
        }
    });
    (base_url, handle)
}

#[test]
fn audit_blind_live_http_mcp_canary_template_fixture_and_oauth_probes() {
    let td = TempDir::new().unwrap();
    let home = td.path().join("home");
    let repo = td.path().join("live-probe-repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&repo).unwrap();

    write_file(
        &repo,
        "PRD.md",
        "# Remote MCP Product\nSupports OAuth 2.1 device pairing and GET /sse streaming.\n",
    );
    write_file(&repo, "contracts/api.md", "# API\n- `GET /sse`\n");

    let secret_canary = "PDD_BLIND_CANARY_deadbeef123456";
    let (base_url, _server) = spawn_mock_http_mcp_server(secret_canary.to_string());
    let mcp_url = format!("{base_url}/mcp");

    let (code, stdout, stderr) = run_pdd(
        &repo,
        &home,
        &[
            "audit",
            "--blind",
            "--dry-run",
            "--endpoint",
            &base_url,
            "--mcp-url",
            &mcp_url,
            "--canary",
            secret_canary,
            "--cold-start-sla-ms",
            "5000",
            "--json",
        ],
        &[],
    );
    assert_eq!(
        code, 1,
        "expected blocking exit 1: stdout={stdout}\nstderr={stderr}"
    );
    // Raw canary MUST NEVER appear anywhere in JSON report or stderr!
    assert!(
        !stdout.contains(secret_canary),
        "raw canary leaked in stdout!"
    );
    assert!(
        !stderr.contains(secret_canary),
        "raw canary leaked in stderr!"
    );

    let json: Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(json["summary"]["outcome"], "Failed");
    assert_eq!(json["summary"]["critical"], 1);
    let findings = json["findings"].as_array().unwrap();
    let categories: Vec<&str> = findings
        .iter()
        .filter_map(|f| f["category"].as_str())
        .collect();
    assert!(categories.contains(&"canary-leak"), "{categories:?}");
    assert!(categories.contains(&"surface-missing"), "{categories:?}");
    assert!(categories.contains(&"template-leak"), "{categories:?}");
    assert!(categories.contains(&"fixture-leak"), "{categories:?}");
    // Verify OAuth well-known discovery routes were probed because PRD mentioned OAuth 2.1
    let targets: Vec<&str> = json["discovered_surfaces"]["probes"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|p| p["target"].as_str())
        .collect();
    assert!(
        targets.contains(&"GET /.well-known/oauth-protected-resource"),
        "{targets:?}"
    );
    assert!(targets.contains(&"MCP initialize"), "{targets:?}");
    assert!(targets.contains(&"MCP tools/list"), "{targets:?}");
}

#[test]
fn audit_blind_integrates_with_pdd_prove_and_detects_manifest_tampering() {
    let td = TempDir::new().unwrap();
    let home = td.path().join("home");
    let repo = td.path().join("prove-repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&repo).unwrap();

    init_git_repo(&repo);
    write_file(&repo, "PRD.md", "# Prove Integration PRD\n");
    write_file(&repo, "README.md", "# Prove Repo\n");
    write_file(&repo, "contracts/api.md", "# Contract\nInitial contract.\n");
    write_file(&repo, ".pdd/.gitignore", "*\n!/.gitignore\n");
    write_file(&repo, "pdd.json", r#"{"verify":{"test":"echo ok"}}"#);
    git_commit_all(&repo, "base");

    // Create a branch with a small doc edit so `pdd prove --base HEAD~1` runs branch verification
    write_file(&repo, "README.md", "# Prove Repo\nUpdated consumer doc.\n");
    git_commit_all(&repo, "feature");

    // 1. Dry-run MUST NOT satisfy `pdd prove`
    let (dc, dout, derr) = run_pdd(
        &repo,
        &home,
        &["audit", "--blind", "--dry-run", "--json"],
        &[],
    );
    assert_eq!(dc, 0, "dry-run failed: {dout}\n{derr}");
    let (pc0, pout0, perr0) = run_pdd(&repo, &home, &["prove", "--base", "HEAD~1", "--json"], &[]);
    assert_eq!(pc0, 0, "prove0 failed: {pout0}\n{perr0}");
    let prove0: Value = serde_json::from_str(&pout0).unwrap();
    assert!(prove0.get("blindAudit").is_none());
    assert_eq!(prove0["proofTiers"]["adversarial"]["status"], "Not proved");

    // 2. Real non-dry-run `pdd audit --blind` persists `.pdd/cache/blind-audit.json`, promoting `pdd prove`!
    let (ac, aout, aerr) = run_pdd(&repo, &home, &["audit", "--blind", "--json"], &[]);
    assert_eq!(ac, 0, "audit failed: {aout}\n{aerr}");
    let audit_val: Value = serde_json::from_str(&aout).unwrap();
    let manifest_sha = audit_val["blind_surface_manifest"]["sha256"]
        .as_str()
        .unwrap()
        .to_string();
    assert!(repo.join(".pdd/cache/blind-audit.json").is_file());

    let (pc1, pout1, perr1) = run_pdd(&repo, &home, &["prove", "--base", "HEAD~1", "--json"], &[]);
    assert_eq!(pc1, 0, "prove1 failed: {pout1}\n{perr1}");
    let prove1: Value = serde_json::from_str(&pout1).unwrap();
    assert_eq!(prove1["blindAudit"]["status"], "Proved");
    assert_eq!(prove1["blindAudit"]["manifestSha256"], manifest_sha);
    assert_eq!(
        prove1["proofTiers"]["adversarial"]["label"],
        "adversarial (blind-consumer)"
    );
    assert_eq!(prove1["proofTiers"]["adversarial"]["status"], "Proved");

    // Human `pdd prove` output surfaces `adversarial (blind-consumer)=Proved`!
    let (pc1h, pout1h, perr1h) = run_pdd(&repo, &home, &["prove", "--base", "HEAD~1"], &[]);
    assert_eq!(pc1h, 0, "prove1 human failed: {pout1h}\n{perr1h}");
    assert!(
        pout1h.contains("adversarial (blind-consumer)=Proved"),
        "expected adversarial (blind-consumer)=Proved in human output:\n{pout1h}"
    );

    // 3. Editing a public contract after audit invalidates the cached receipt (anti-tamper!)
    write_file(
        &repo,
        "contracts/api.md",
        "# Contract\nTampered after audit!\n",
    );
    let (pc2, pout2, perr2) = run_pdd(&repo, &home, &["prove", "--base", "HEAD~1", "--json"], &[]);
    assert_eq!(pc2, 0, "prove2 failed: {pout2}\n{perr2}");
    let prove2: Value = serde_json::from_str(&pout2).unwrap();
    assert_eq!(prove2["blindAudit"]["status"], "Stale");
    assert_eq!(prove2["blindAudit"]["reason"], "manifest-sha-mismatch");
    assert_eq!(prove2["proofTiers"]["adversarial"]["status"], "Not proved");
}

#[cfg(unix)]
#[test]
fn audit_blind_ai_provider_runs_inside_isolated_readonly_sandbox_and_filters_citations() {
    use std::os::unix::fs::PermissionsExt;

    let td = TempDir::new().unwrap();
    let home = td.path().join("home");
    let repo = td.path().join("ai-repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&repo).unwrap();

    init_git_repo(&repo);
    write_file(&repo, "PRD.md", "# AI Oracle PRD\n");
    write_file(
        &repo,
        "contracts/api.md",
        "# Public API\nMissing cancel endpoint.\n",
    );
    write_file(&repo, "src/secret.rs", "fn secret() {}\n");
    write_file(&repo, "prompts/app.prompt.md", "# Prompt\n");
    git_commit_all(&repo, "init");

    // Fake codex provider script that verifies mechanical isolation in its own cwd,
    // verifies `--model` and `-c model_reasoning_effort=high`, and returns 1 valid + 1 unverified finding.
    let fake_codex = td.path().join("fake-codex.sh");
    let script = r#"#!/bin/sh
set -eu
# 1. Assert mechanical isolation: internal dirs MUST NOT exist in provider cwd!
if [ -e src ] || [ -e prompts ] || [ -e .git ] || [ -e tests ]; then
  echo "ISOLATION BREACH IN PROVIDER CWD" >&2
  exit 99
fi
# 2. Assert public deliverables DO exist in provider cwd!
if [ ! -f PRD.md ] || [ ! -f contracts/api.md ]; then
  echo "MISSING PUBLIC DELIVERABLES IN PROVIDER CWD" >&2
  exit 98
fi
# 3. Verify --model and effort args were passed
ARGS="$*"
echo "$ARGS" | grep -q -- "--model gpt-test-5" || { echo "MISSING MODEL ARG: $ARGS" >&2; exit 97; }
echo "$ARGS" | grep -q -- "model_reasoning_effort=high" || { echo "MISSING EFFORT ARG: $ARGS" >&2; exit 96; }
# Find --output-last-message target if passed
OUT=""
while [ $# -gt 0 ]; do
  if [ "$1" = "--output-last-message" ]; then
    shift
    OUT="$1"
  fi
  shift || true
done
JSON='{"findings":[{"severity":"high","category":"surface-missing","title":"Cancel tool missing","summary":"Public contract omits cancel method.","source":"contracts/api.md","line":2,"excerpt":"Missing cancel endpoint.","recommendation":"Add cancel tool."},{"severity":"critical","category":"security-invariant","title":"Hallucinated internal finding","summary":"Should be dropped because src/secret.rs is outside blind surface.","source":"src/secret.rs","line":1,"excerpt":"fn secret()","recommendation":"Ignore."}]}'
if [ -n "$OUT" ]; then
  printf '%s\n' "$JSON" > "$OUT"
else
  printf '%s\n' "$JSON"
fi
"#;
    fs::write(&fake_codex, script).unwrap();
    fs::set_permissions(&fake_codex, fs::Permissions::from_mode(0o755)).unwrap();

    let (code, stdout, stderr) = run_pdd(
        &repo,
        &home,
        &[
            "audit",
            "--blind",
            "--provider",
            "codex",
            "--model",
            "gpt-test-5",
            "--effort",
            "high",
            "--json",
        ],
        &[("PDD_CODEX_BIN", fake_codex.to_str().unwrap())],
    );
    assert_eq!(
        code, 1,
        "expected exit 1 for valid high finding: stdout={stdout}\nstderr={stderr}"
    );
    let json: Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(json["oracle"]["mode"], "ai-blind-consumer");
    assert_eq!(json["oracle"]["provider"], "codex");
    assert_eq!(json["oracle"]["model"], "gpt-test-5");
    assert_eq!(json["oracle"]["effort"], "high");
    assert_eq!(json["oracle"]["status"], "completed");
    // Only the finding citing `contracts/api.md` survives; `src/secret.rs` is DROPPED!
    assert_eq!(json["summary"]["critical"], 0);
    assert_eq!(json["summary"]["high"], 1);
    assert_eq!(json["findings"].as_array().unwrap().len(), 1);
    assert_eq!(
        json["findings"][0]["evidence"][0]["source"],
        "contracts/api.md"
    );
}

#[cfg(unix)]
#[test]
fn audit_blind_cli_bin_doc_parity_and_require_repro_promotion() {
    use std::os::unix::fs::PermissionsExt;

    let td = TempDir::new().unwrap();
    let home = td.path().join("home");
    let repo = td.path().join("cli-parity-repo");
    let repro_dir = td.path().join("repros");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&repo).unwrap();
    fs::create_dir_all(&repro_dir).unwrap();

    init_git_repo(&repo);
    write_file(
        &repo,
        "README.md",
        "# Companion CLI\nRun `companion pair` to pair devices and `companion status` to inspect.\n",
    );
    git_commit_all(&repo, "init");

    // Fake companion CLI that only implements `status` (missing documented `pair`!)
    let fake_cli = td.path().join("companion");
    fs::write(
        &fake_cli,
        "#!/bin/sh\necho 'Usage: companion <command>'\necho 'Commands:'\necho '  status  Show status'\n",
    )
    .unwrap();
    fs::set_permissions(&fake_cli, fs::Permissions::from_mode(0o755)).unwrap();

    // Candidate repro script for BA-001 that deterministically fails against HEAD (`exit 1`)
    let repro_script = repro_dir.join("BA-001.sh");
    fs::write(
        &repro_script,
        "#!/bin/sh\necho 'repro: companion pair missing from --help' >&2\nexit 1\n",
    )
    .unwrap();
    fs::set_permissions(&repro_script, fs::Permissions::from_mode(0o755)).unwrap();

    let (code, stdout, stderr) = run_pdd(
        &repo,
        &home,
        &[
            "audit",
            "--blind",
            "--cli-bin",
            fake_cli.to_str().unwrap(),
            "--require-repro",
            "--repro-dir",
            repro_dir.to_str().unwrap(),
            "--promote-repros",
            "--json",
        ],
        &[],
    );
    assert_eq!(code, 1, "expected exit 1: stdout={stdout}\nstderr={stderr}");
    let json: Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(json["summary"]["high"], 1);
    assert_eq!(json["repro_gate"]["required"], true);
    assert_eq!(json["repro_gate"]["admitted"], 1);
    assert_eq!(json["repro_gate"]["rejected_unreproduced"], 0);
    assert_eq!(json["findings"][0]["category"], "doc-cli-parity");
    assert_eq!(
        json["findings"][0]["repro"]["status"],
        "verified-fails-head"
    );
    assert!(
        repo.join("tests/regressions/blind_ba_001.sh").is_file(),
        "expected verified repro to be promoted to tests/regressions/blind_ba_001.sh"
    );
}

#[test]
fn audit_blind_nested_docs_prompts_monorepo_and_include_stories_prove_flow() {
    let td = TempDir::new().unwrap();
    let home = td.path().join("home");
    let repo = td.path().join("multi-lang-repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&repo).unwrap();

    init_git_repo(&repo);
    write_file(&repo, "pdd.json", "{\"verify\":{\"test\":\"true\"}}\n");
    write_file(&repo, ".pdd/.gitignore", "cache/\n");
    write_file(&repo, "README.md", "# Polyglot App\n");
    write_file(&repo, "contracts/api.md", "# API\nGET /health\n");
    write_file(&repo, "docs/guide.md", "# Guide\n");
    write_file(&repo, "docs/prompts/v21/README.md", "# Internal prompt\n");
    write_file(&repo, "docs/src/hidden.md", "# Internal src doc\n");
    write_file(&repo, "docs/node_modules/pkg/README.md", "# Dep readme\n");
    write_file(&repo, "docs/leak.kt", "fun secret() {}\n");
    write_file(&repo, "user_stories/flow.md", "# Consumer Flow v1\n");
    write_file(&repo, "src/main.py", "print('py')\n");
    write_file(&repo, "src/index.ts", "export const ok = true;\n");
    write_file(&repo, "crates/core/src/lib.rs", "pub fn ok() {}\n");
    write_file(&repo, "cmd/server/main.go", "package main\n");
    write_file(&repo, "services/web/node_modules/pkg/README.md", "# Huge\n");
    write_file(&repo, "services/api/.venv/README.md", "# Venv\n");
    write_file(&repo, ".worktrees/w1/docs/prd.md", "# Worktree\n");
    git_commit_all(&repo, "init");

    let (code, stdout, stderr) = run_pdd(
        &repo,
        &home,
        &["audit", "--blind", "--include-stories", "--json"],
        &[],
    );
    assert_eq!(code, 0, "expected exit 0: stdout={stdout}\nstderr={stderr}");
    let json: Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(json["include_stories"], true);
    assert_eq!(json["blind_surface_manifest"]["isolated_ok"], true);
    let paths: Vec<&str> = json["blind_surface_manifest"]["files"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["path"].as_str())
        .collect();
    assert_eq!(
        paths,
        vec![
            "README.md",
            "contracts/api.md",
            "docs/guide.md",
            "user_stories/flow.md",
        ]
    );

    // `pdd prove --base HEAD --json` must verify the `--include-stories` receipt as Proved.
    let (pcode, pout, perr) = run_pdd(&repo, &home, &["prove", "--base", "HEAD", "--json"], &[]);
    assert_eq!(pcode, 0, "prove failed: stdout={pout}\nstderr={perr}");
    let pjson: Value = serde_json::from_str(&pout).expect("valid prove JSON");
    assert_eq!(pjson["blindAudit"]["status"], "Proved");
    assert_eq!(pjson["proofTiers"]["adversarial"]["status"], "Proved");

    // Modifying the included story must invalidate the cached receipt to Stale.
    write_file(&repo, "user_stories/flow.md", "# Consumer Flow v2\n");
    let (_pcode2, pout2, _perr2) =
        run_pdd(&repo, &home, &["prove", "--base", "HEAD", "--json"], &[]);
    let pjson2: Value = serde_json::from_str(&pout2).expect("valid prove JSON 2");
    assert_eq!(pjson2["blindAudit"]["status"], "Stale");
    assert_eq!(pjson2["blindAudit"]["reason"], "manifest-sha-mismatch");
    assert_eq!(pjson2["proofTiers"]["adversarial"]["status"], "Not proved");

    // On Unix/macOS, `/tmp/...` export path succeeds while a user symlink inside `/tmp/...` exits 2.
    #[cfg(unix)]
    {
        let unique = format!(
            "pdd-blind-cli-tmp-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        );
        let tmp_base = Path::new("/tmp").join(&unique);
        let target_dir = tmp_base.join("target");
        let evil_link = tmp_base.join("evil-link");
        let good_export = tmp_base.join("bundle");
        fs::create_dir_all(&target_dir).unwrap();
        std::os::unix::fs::symlink(&target_dir, &evil_link).unwrap();

        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(tmp_base);

        let (ecode, eout, eerr) = run_pdd(
            &repo,
            &home,
            &[
                "audit",
                "--blind",
                "--dry-run",
                "--export-bundle",
                good_export.to_str().unwrap(),
                "--json",
            ],
            &[],
        );
        assert_eq!(
            ecode, 0,
            "expected /tmp export to succeed: stdout={eout}\nstderr={eerr}"
        );
        assert!(good_export.join("blind_surface_manifest.json").is_file());

        let (bad_code, _bad_out, bad_err) = run_pdd(
            &repo,
            &home,
            &[
                "audit",
                "--blind",
                "--dry-run",
                "--export-bundle",
                evil_link.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(
            bad_code, 2,
            "expected user symlink under /tmp to fail closed with exit 2: {bad_err}"
        );
    }
}
