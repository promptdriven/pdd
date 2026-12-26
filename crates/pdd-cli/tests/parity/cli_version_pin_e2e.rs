use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::TempDir;

fn pdd_bin() -> &'static str {
    env!("CARGO_BIN_EXE_pdd")
}

fn git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "Test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .output()
        .unwrap();
    assert!(out.status.success(), "git {args:?} failed");
}

fn run_pdd(cwd: &Path, home: &Path, args: &[&str]) -> (i32, String, String) {
    let cloud = EphemeralCloudOkStub::start();
    let out = Command::new(pdd_bin())
        .args(args)
        .current_dir(cwd)
        .env("HOME", home)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_STATE_DIR", home.join(".pdd-state"))
        .env("PDD_ACCOUNTS_URL", &cloud.origin)
        .output()
        .unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn compiled_pdd_binary_checks_version_pin_across_doctor_lint_and_prove() {
    let tmp = TempDir::new().unwrap();
    let home = tmp.path().join("home");
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&repo).unwrap();

    git(&repo, &["init", "-q", "-b", "main"]);
    fs::write(repo.join("README.md"), "# Pin E2E\n").unwrap();
    fs::write(
        repo.join("pdd.json"),
        r#"{"min_cli_version":"99.0.0","verify":{"test":"true"}}"#,
    )
    .unwrap();
    git(&repo, &["add", "."]);
    git(&repo, &["commit", "-q", "-m", "base"]);
    git(&repo, &["checkout", "-q", "-b", "feat"]);
    fs::write(repo.join("README.md"), "# Pin E2E v2\n").unwrap();
    git(&repo, &["add", "README.md"]);
    git(&repo, &["commit", "-q", "-m", "docs"]);

    // 1. `pdd doctor --json` reports runtime_engine: rust + version_drift: true
    let (doc_code, doc_out, _doc_err) = run_pdd(&repo, &home, &["doctor", "--json"]);
    assert_eq!(doc_code, 1, "drifted version pin should make doctor exit 1");
    let doc_json: Value = serde_json::from_str(&doc_out).unwrap();
    assert_eq!(doc_json["runtime_engine"], "rust");
    assert_eq!(doc_json["checks"]["runtime"]["runtime_engine"], "rust");
    assert_eq!(doc_json["checks"]["version_pin"]["status"], "warn");
    assert_eq!(doc_json["checks"]["version_pin"]["version_drift"], true);
    assert_eq!(
        doc_json["checks"]["version_pin"]["min_cli_version"],
        "99.0.0"
    );

    // 2. `pdd lint --json` passes without a CLI version finding
    let (lint_code, lint_out, lint_err) = run_pdd(&repo, &home, &["lint", "--json"]);
    assert_eq!(lint_code, 0, "stderr={lint_err}");
    let lint_json: Value = serde_json::from_str(&lint_out).unwrap();
    assert!(!lint_json["findings"]
        .as_array()
        .unwrap()
        .iter()
        .any(|f| f["code"] == "cli-version-drift" && f["severity"] == "warn"));

    // 3. `pdd prove --json` records cliVersionCheck with drift, and human `pdd prove` prints warning
    let (prove_code, prove_out, prove_err) = run_pdd(&repo, &home, &["prove", "--json"]);
    assert_eq!(prove_code, 0, "stderr={prove_err}");
    let prove_json: Value = serde_json::from_str(&prove_out).unwrap();
    assert_eq!(prove_json["outcome"], "Proved");
    assert_eq!(prove_json["cliVersionCheck"]["status"], "drift");
    assert_eq!(prove_json["cliVersionCheck"]["drifted"], true);

    let (prove_h_code, prove_h_out, _) = run_pdd(&repo, &home, &["prove"]);
    assert_eq!(prove_h_code, 0);
    assert!(
        prove_h_out.contains("⚠ CLI version:") && prove_h_out.contains("99.0.0"),
        "human prove output should warn on version drift: {prove_h_out}"
    );
}

struct EphemeralCloudOkStub {
    origin: String,
    stop: std::sync::Arc<std::sync::atomic::AtomicBool>,
    handle: Option<std::thread::JoinHandle<()>>,
}

impl EphemeralCloudOkStub {
    fn start() -> Self {
        use std::io::{Read as _, Write as _};
        use std::sync::atomic::Ordering;
        let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind cloud stub");
        let addr = listener.local_addr().unwrap();
        listener.set_nonblocking(true).unwrap();
        let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let stop_c = std::sync::Arc::clone(&stop);
        let handle = std::thread::spawn(move || {
            while !stop_c.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut s, _)) => {
                        let _ = s.set_nonblocking(false);
                        let _ = s.set_read_timeout(Some(std::time::Duration::from_millis(200)));
                        let mut buf = [0u8; 512];
                        let _ = s.read(&mut buf);
                        let _ = s.write_all(
                            b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                        );
                        let _ = s.flush();
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        std::thread::sleep(std::time::Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });
        Self {
            origin: format!("http://{addr}"),
            stop,
            handle: Some(handle),
        }
    }
}

impl Drop for EphemeralCloudOkStub {
    fn drop(&mut self) {
        self.stop.store(true, std::sync::atomic::Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}
