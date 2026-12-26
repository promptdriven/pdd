//! End-to-end binary tests for issue #4092:
//! - `pdd accounts auto on` is removed (exit 2, points to `pdd-codex` and `pdd-claude`, zero mutations)
//! - First normal `pdd` run after upgrade removes legacy `# >>> pdd accounts auto >>>` blocks
//!   from `.zshrc`, `.bashrc`, and `.config/fish/config.fish` and prints one line on stderr
//! - Second run prints nothing on stderr
//! - `pdd accounts status` never reports auto-switch as on
//! - `pdd accounts auto status` stays read-only and `pdd accounts auto off` cleans up
//! - `pdd doctor` stays strictly read-only

use serde_json::Value;
use std::fs;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::process::Command;
use tempfile::tempdir;

const LEGACY_SH_BLOCK: &str = "# >>> pdd accounts auto >>>\nunalias codex claude 2>/dev/null || true\ncodex() { pdd-codex \"$@\"; }\nclaude() { pdd-claude \"$@\"; }\n# <<< pdd accounts auto <<<\n";
const LEGACY_FISH_BLOCK: &str = "# >>> pdd accounts auto >>>\nfunctions -e codex claude 2>/dev/null; or true\nfunction codex --wraps codex\n  command pdd-codex $argv\nend\n# <<< pdd accounts auto <<<";

fn pdd_bin() -> &'static str {
    env!("CARGO_BIN_EXE_pdd")
}

#[test]
fn cli_accounts_auto_on_removed_and_first_run_cleans_all_three_profiles() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let fish_dir = home.join(".config/fish");
    fs::create_dir_all(&fish_dir).unwrap();
    fs::create_dir_all(&state).unwrap();

    fs::write(
        home.join(".zshrc"),
        format!("alias claude='echo my-zsh-claude'\n\n{LEGACY_SH_BLOCK}"),
    )
    .unwrap();
    fs::write(
        home.join(".bashrc"),
        format!("alias claude='echo my-bash-claude'\n{LEGACY_SH_BLOCK}export KEEP_BASH=1\n"),
    )
    .unwrap();
    fs::write(
        fish_dir.join("config.fish"),
        format!("alias claude 'echo my-fish-claude'\n{LEGACY_FISH_BLOCK}"),
    )
    .unwrap();

    // 1. `pdd accounts auto on` fails closed (exit 2), mentions pdd-codex & pdd-claude, touches nothing.
    let on_out = Command::new(pdd_bin())
        .args(["accounts", "auto", "on"])
        .current_dir(tmp.path())
        .env("HOME", &home)
        .env_remove("XDG_CONFIG_HOME")
        .env("PDD_STATE_DIR", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(on_out.status.code(), Some(2));
    let on_err = String::from_utf8_lossy(&on_out.stderr);
    assert!(
        on_err.contains("pdd-codex") && on_err.contains("pdd-claude"),
        "stderr={on_err}"
    );
    assert!(fs::read_to_string(home.join(".zshrc"))
        .unwrap()
        .contains("# >>> pdd accounts auto >>>"));

    // 2. `pdd accounts auto status` stays read-only and reports the existing blocks.
    let auto_status_before = Command::new(pdd_bin())
        .args(["accounts", "auto", "status"])
        .current_dir(tmp.path())
        .env("HOME", &home)
        .env_remove("XDG_CONFIG_HOME")
        .env("PDD_STATE_DIR", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(auto_status_before.status.code(), Some(0));
    let auto_status_stdout = String::from_utf8_lossy(&auto_status_before.stdout);
    assert!(
        auto_status_stdout.contains("Terminal auto-switch: on ("),
        "stdout={auto_status_stdout}"
    );

    // 3. `pdd doctor` writes zero files (must not mutate profiles).
    let cloud = EphemeralCloudOkStub::start();
    let _doctor = Command::new(pdd_bin())
        .args(["doctor", "--json"])
        .current_dir(tmp.path())
        .env("HOME", &home)
        .env_remove("XDG_CONFIG_HOME")
        .env("PDD_STATE_DIR", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_ACCOUNTS_URL", &cloud.origin)
        .output()
        .unwrap();
    assert!(fs::read_to_string(home.join(".bashrc"))
        .unwrap()
        .contains("# >>> pdd accounts auto >>>"));

    // 3b. Read-only & --json commands (`pdd --version`, `pdd lint --graph`, `pdd accounts status --json`)
    //     MUST NEVER rewrite shell rc files or pollute stdout JSON.
    let ver_ro = Command::new(pdd_bin())
        .arg("--version")
        .current_dir(tmp.path())
        .env("HOME", &home)
        .env_remove("XDG_CONFIG_HOME")
        .env("PDD_STATE_DIR", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(ver_ro.status.code(), Some(0));
    assert!(fs::read_to_string(home.join(".zshrc"))
        .unwrap()
        .contains("# >>> pdd accounts auto >>>"));
    assert!(fs::read_to_string(fish_dir.join("config.fish"))
        .unwrap()
        .contains("# >>> pdd accounts auto >>>"));

    let graph_out = Command::new(pdd_bin())
        .args(["lint", "--graph", "--no-git"])
        .current_dir(tmp.path())
        .env("HOME", &home)
        .env_remove("XDG_CONFIG_HOME")
        .env("PDD_STATE_DIR", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(graph_out.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&graph_out.stderr), "");
    let graph_json: Value = serde_json::from_slice(&graph_out.stdout)
        .expect("pdd lint --graph stdout must remain pure JSON");
    assert_eq!(graph_json["schema_version"], "pdd.arch-graph.v1");
    assert!(fs::read_to_string(home.join(".zshrc"))
        .unwrap()
        .contains("# >>> pdd accounts auto >>>"));
    assert!(fs::read_to_string(fish_dir.join("config.fish"))
        .unwrap()
        .contains("# >>> pdd accounts auto >>>"));

    let st_json_before = Command::new(pdd_bin())
        .args(["accounts", "status", "--json"])
        .current_dir(tmp.path())
        .env("HOME", &home)
        .env_remove("XDG_CONFIG_HOME")
        .env("PDD_STATE_DIR", &state)
        .env("PDD_ACCOUNTS_URL", "http://127.0.0.1:1")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(st_json_before.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&st_json_before.stderr), "");
    assert!(serde_json::from_slice::<Value>(&st_json_before.stdout).is_ok());
    assert!(fs::read_to_string(home.join(".zshrc"))
        .unwrap()
        .contains("# >>> pdd accounts auto >>>"));

    // 4. First allowlisted non-JSON entrypoint (`pdd accounts status`) removes all 3 blocks
    //    and prints one line on stderr, gated once per CLI version.
    let st_human_first = Command::new(pdd_bin())
        .args(["accounts", "status"])
        .current_dir(tmp.path())
        .env("HOME", &home)
        .env_remove("XDG_CONFIG_HOME")
        .env("PDD_STATE_DIR", &state)
        .env("PDD_ACCOUNTS_URL", "http://127.0.0.1:1")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(st_human_first.status.code(), Some(0));
    let ver1_err = String::from_utf8_lossy(&st_human_first.stderr);
    let notice_lines: Vec<&str> = ver1_err
        .lines()
        .filter(|l| l.contains("Removed PDD shell auto-switch block"))
        .collect();
    assert_eq!(notice_lines.len(), 1, "stderr={ver1_err}");
    assert!(notice_lines[0].contains(".zshrc"));
    assert!(notice_lines[0].contains(".bashrc"));
    assert!(notice_lines[0].contains("config.fish"));

    assert_eq!(
        fs::read_to_string(home.join(".zshrc")).unwrap(),
        "alias claude='echo my-zsh-claude'\n\n"
    );
    assert_eq!(
        fs::read_to_string(home.join(".bashrc")).unwrap(),
        "alias claude='echo my-bash-claude'\nexport KEEP_BASH=1\n"
    );
    assert_eq!(
        fs::read_to_string(fish_dir.join("config.fish")).unwrap(),
        "alias claude 'echo my-fish-claude'\n"
    );

    // 5. Second allowlisted run at the same CLI version prints NO cleanup notice (once-per-version gate).
    let st_human_second = Command::new(pdd_bin())
        .args(["accounts", "status"])
        .current_dir(tmp.path())
        .env("HOME", &home)
        .env_remove("XDG_CONFIG_HOME")
        .env("PDD_STATE_DIR", &state)
        .env("PDD_ACCOUNTS_URL", "http://127.0.0.1:1")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(st_human_second.status.code(), Some(0));
    assert!(
        !String::from_utf8_lossy(&st_human_second.stderr)
            .contains("Removed PDD shell auto-switch block"),
        "stderr={}",
        String::from_utf8_lossy(&st_human_second.stderr)
    );

    // 6. `pdd accounts status` (human and JSON) does not report auto-switch as on.
    let st_human = Command::new(pdd_bin())
        .args(["accounts", "status"])
        .current_dir(tmp.path())
        .env("HOME", &home)
        .env_remove("XDG_CONFIG_HOME")
        .env("PDD_STATE_DIR", &state)
        .env("PDD_ACCOUNTS_URL", "http://127.0.0.1:1")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(st_human.status.code(), Some(0));
    let st_text = String::from_utf8_lossy(&st_human.stdout);
    assert!(st_text.contains("Auto-switch:  off"), "stdout={st_text}");
    assert!(!st_text.contains("Auto-switch:  on"), "stdout={st_text}");

    let st_json = Command::new(pdd_bin())
        .args(["accounts", "status", "--json"])
        .current_dir(tmp.path())
        .env("HOME", &home)
        .env_remove("XDG_CONFIG_HOME")
        .env("PDD_STATE_DIR", &state)
        .env("PDD_ACCOUNTS_URL", "http://127.0.0.1:1")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(st_json.status.code(), Some(0));
    let parsed: Value = serde_json::from_slice(&st_json.stdout).unwrap();
    assert_eq!(parsed["auto_switch"]["enabled"], false);
    assert_eq!(parsed["auto_switch"]["profiles"], serde_json::json!([]));

    // 7. Re-seed a block and verify `pdd accounts auto off` cleans it cleanly.
    fs::write(
        home.join(".bashrc"),
        format!("export OK=1\n{LEGACY_SH_BLOCK}"),
    )
    .unwrap();
    let off_out = Command::new(pdd_bin())
        .args(["accounts", "auto", "off"])
        .current_dir(tmp.path())
        .env("HOME", &home)
        .env_remove("XDG_CONFIG_HOME")
        .env("PDD_STATE_DIR", &state)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(off_out.status.code(), Some(0));
    assert_eq!(
        fs::read_to_string(home.join(".bashrc")).unwrap(),
        "export OK=1\n"
    );

    // 8. Boundary: read-only directory containing a legacy block fails open without crashing `pdd`.
    let ro_home = tmp.path().join("ro-home");
    let ro_state = tmp.path().join("ro-state");
    fs::create_dir_all(&ro_home).unwrap();
    fs::create_dir_all(&ro_state).unwrap();
    fs::write(ro_home.join(".bashrc"), LEGACY_SH_BLOCK).unwrap();
    fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o555)).unwrap();
    let ro_out = Command::new(pdd_bin())
        .args(["accounts", "status"])
        .current_dir(tmp.path())
        .env("HOME", &ro_home)
        .env_remove("XDG_CONFIG_HOME")
        .env("PDD_STATE_DIR", &ro_state)
        .env("PDD_ACCOUNTS_URL", "http://127.0.0.1:1")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    // Restore perms before tempdir drop!
    fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o755)).unwrap();
    assert_eq!(ro_out.status.code(), Some(0));
    assert!(
        !String::from_utf8_lossy(&ro_out.stderr).contains("Removed PDD shell auto-switch block")
    );

    // 9. Boundary: UTF-8 multi-byte character immediately preceding AUTO_BEGIN never panics.
    let utf8_home = tmp.path().join("utf8-home");
    let utf8_state = tmp.path().join("utf8-state");
    fs::create_dir_all(&utf8_home).unwrap();
    fs::create_dir_all(&utf8_state).unwrap();
    fs::write(
        utf8_home.join(".bashrc"),
        format!("echo \"café\"\n{LEGACY_SH_BLOCK}export KEEP_UTF8=1\n"),
    )
    .unwrap();
    let utf8_out = Command::new(pdd_bin())
        .args(["accounts", "status"])
        .current_dir(tmp.path())
        .env("HOME", &utf8_home)
        .env_remove("XDG_CONFIG_HOME")
        .env("PDD_STATE_DIR", &utf8_state)
        .env("PDD_ACCOUNTS_URL", "http://127.0.0.1:1")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(utf8_out.status.code(), Some(0));
    assert_eq!(
        fs::read_to_string(utf8_home.join(".bashrc")).unwrap(),
        "echo \"café\"\nexport KEEP_UTF8=1\n"
    );

    // 10. Safety: `pdd setup` must NEVER write into a repository through a symlinked profile.
    let setup_home = tmp.path().join("setup-home");
    let setup_state = tmp.path().join("setup-state");
    let fake_repo = tmp.path().join("user-repo");
    fs::create_dir_all(&setup_home).unwrap();
    fs::create_dir_all(&setup_state).unwrap();
    fs::create_dir_all(&fake_repo).unwrap();
    let repo_profile = fake_repo.join("zshrc");
    let repo_profile_before = format!("alias claude='echo repo-claude'\n\n{LEGACY_SH_BLOCK}");
    fs::write(&repo_profile, &repo_profile_before).unwrap();
    symlink(&repo_profile, setup_home.join(".zshrc")).unwrap();
    let setup_out = Command::new(pdd_bin())
        .args(["setup", "--skip-repo"])
        .current_dir(&fake_repo)
        .env("HOME", &setup_home)
        .env_remove("XDG_CONFIG_HOME")
        .env("PDD_STATE_DIR", &setup_state)
        .env("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(setup_out.status.code(), Some(0));
    assert_eq!(
        fs::read_to_string(&repo_profile).unwrap(),
        repo_profile_before,
        "pdd setup must never rewrite a profile symlinked into the user's repo"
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
