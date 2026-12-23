use pdd_runtime::telemetry::{is_telemetry_enabled, telemetry_file_path};
use pdd_setup::{
    run_setup_with_cloud_status, CloudAccessStatus, Privilege, RunSetupOptions, SetupHooks,
};
use std::collections::BTreeMap;
use std::fs;
use std::io::{Cursor, Read, Write};
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

fn serial() -> std::sync::MutexGuard<'static, ()> {
    static LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
    LOCK.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn make_exec(path: &Path, body: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, body).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }
}

struct Machine {
    _tmp: tempfile::TempDir,
    root: PathBuf,
    home: PathBuf,
    cwd: PathBuf,
    bin: PathBuf,
}

impl Machine {
    fn new() -> Self {
        let tmp = tempdir().unwrap();
        let root = tmp.path().to_path_buf();
        let (home, cwd, bin) = (root.join("home"), root.join("work"), root.join("bin"));
        for dir in [&home, &cwd, &bin] {
            fs::create_dir_all(dir).unwrap();
        }
        Self {
            _tmp: tmp,
            root,
            home,
            cwd,
            bin,
        }
    }

    fn ready(&self) {
        make_exec(
            &self.bin.join("git"),
            "#!/bin/sh\necho 'git version 2.45.0'\n",
        );
        make_exec(&self.bin.join("node"), "#!/bin/sh\necho v22.18.0\n");
        make_exec(&self.bin.join("codex"), "#!/bin/sh\nexit 0\n");
        make_exec(&self.bin.join("claude"), "#!/bin/sh\nexit 0\n");
        fs::create_dir_all(self.home.join(".codex")).unwrap();
        fs::write(self.home.join(".codex/config.toml"), "# codex\n").unwrap();
    }

    fn env(&self) -> BTreeMap<String, String> {
        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), self.home.to_string_lossy().into_owned());
        env.insert("PATH".to_string(), self.bin.to_string_lossy().into_owned());
        env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
        env.insert("PDD_SETUP_NO_INSTALL".to_string(), "1".to_string());
        env
    }
}

struct MockCloud {
    url: String,
    calls: Arc<Mutex<Vec<(String, String, String)>>>,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl MockCloud {
    fn start() -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        listener.set_nonblocking(true).unwrap();
        let calls = Arc::new(Mutex::new(Vec::<(String, String, String)>::new()));
        let calls_srv = Arc::clone(&calls);
        let stop = Arc::new(AtomicBool::new(false));
        let stop_srv = Arc::clone(&stop);
        let handle = thread::spawn(move || {
            while !stop_srv.load(Ordering::SeqCst) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
                        let mut buf = [0u8; 4096];
                        let n = stream.read(&mut buf).unwrap_or(0);
                        let raw = String::from_utf8_lossy(&buf[..n]).into_owned();
                        let first_line = raw.lines().next().unwrap_or("").to_string();
                        let auth = raw
                            .lines()
                            .find(|l| l.to_ascii_lowercase().starts_with("authorization:"))
                            .unwrap_or("")
                            .to_string();
                        let body = raw.split("\r\n\r\n").nth(1).unwrap_or("").to_string();
                        calls_srv
                            .lock()
                            .unwrap()
                            .push((first_line, auth, body.clone()));
                        let parsed: serde_json::Value =
                            serde_json::from_str(&body).unwrap_or(serde_json::json!({}));
                        let opt_out = parsed["agent_timing_opt_out"].as_bool().unwrap_or(false);
                        let resp_body = serde_json::json!({
                            "agent_timing_opt_out": opt_out,
                            "updated_at": "2026-12-23T22:00:00Z"
                        })
                        .to_string();
                        let reply = format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                            resp_body.len(),
                            resp_body
                        );
                        let _ = stream.write_all(reply.as_bytes());
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });
        Self {
            url: format!("http://{addr}"),
            calls,
            stop,
            handle: Some(handle),
        }
    }

    fn count(&self) -> usize {
        self.calls.lock().unwrap().len()
    }
}

impl Drop for MockCloud {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn run_setup_case(
    m: &Machine,
    env: &BTreeMap<String, String>,
    interactive: bool,
    yes: bool,
    update: bool,
    replies: &str,
) -> (i32, String, String) {
    let mut cloud = |_: &mut Cursor<Vec<u8>>, _: &mut Vec<u8>| CloudAccessStatus::Approved;
    let mut accounts =
        |_: bool, _: &[&str], _: &mut Cursor<Vec<u8>>, _: &mut Vec<u8>| Vec::<String>::new();
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let bin_path = m.root.join("pdd");
    let code = run_setup_with_cloud_status(
        &RunSetupOptions {
            package_root: None,
            current_bin: Some(bin_path.as_path()),
            cwd: &m.cwd,
            env,
            yes,
            update,
            interactive,
            skills_dir: None,
            skip_host_warnings: true,
            agents: &["codex", "claude"],
            prompt_space: false,
        },
        SetupHooks {
            privilege: Some(Privilege::Root),
            setup_accounts: Some(&mut accounts),
            ..Default::default()
        },
        Some(&mut cloud),
        Cursor::new(replies.as_bytes().to_vec()),
        &mut stdout,
        &mut stderr,
    );
    (
        code,
        String::from_utf8_lossy(&stdout).into_owned(),
        String::from_utf8_lossy(&stderr).into_owned(),
    )
}

#[cfg(unix)]
#[test]
fn interactive_enter_y_n_persist_0600_sync_cloud_and_repeat_respects_saved_choice() {
    use std::os::unix::fs::PermissionsExt;
    let _serial = serial();
    let srv = MockCloud::start();

    // 1. Pressing Enter enables telemetry, writes mode 0600 file, syncs cloud, completes setup.
    let m1 = Machine::new();
    m1.ready();
    let mut env1 = m1.env();
    env1.insert("GH_TOKEN".to_string(), "gho_setup_4329".to_string());
    env1.insert("PDD_ACCOUNTS_URL".to_string(), srv.url.clone());
    // Replies: MCP (n), Prompt Space (Enter), Telemetry (Enter)
    let (code, out, err) = run_setup_case(&m1, &env1, true, false, false, "n\n\n\n");
    assert_eq!(code, 0, "stderr={err}\nstdout={out}");
    assert!(err.is_empty(), "stderr={err}");
    assert!(
        out.contains(
            "Share anonymous active timing stats (never code, prompt text, or file names; recommended: on)? [Y/n] "
        ),
        "{out}"
    );
    assert!(
        out.contains("Coding-agent timing telemetry: on (saved in ~/.pdd/telemetry.json, synced to PDD Cloud; change anytime with `pdd telemetry off`)."),
        "{out}"
    );
    assert_eq!(out.trim_end().lines().last(), Some("Setup complete."));
    let tel1 = telemetry_file_path(&m1.home);
    assert_eq!(fs::read_to_string(&tel1).unwrap(), "{\"enabled\":true}\n");
    assert_eq!(
        fs::metadata(&tel1).unwrap().permissions().mode() & 0o777,
        0o600
    );
    assert!(is_telemetry_enabled(&BTreeMap::new(), &m1.home));

    // 2. Answering `n` persists opt-out (0600), syncs cloud, and STILL finishes with Setup complete.
    let m2 = Machine::new();
    m2.ready();
    let mut env2 = m2.env();
    env2.insert("GH_TOKEN".to_string(), "gho_setup_4329".to_string());
    env2.insert("PDD_ACCOUNTS_URL".to_string(), srv.url.clone());
    let (code2, out2, err2) = run_setup_case(&m2, &env2, true, false, false, "n\n\nn\n");
    assert_eq!(code2, 0, "stderr={err2}\nstdout={out2}");
    assert!(err2.is_empty(), "stderr={err2}");
    assert!(
        out2.contains("Coding-agent timing telemetry: off (saved in ~/.pdd/telemetry.json, synced to PDD Cloud; change anytime with `pdd telemetry on`)."),
        "{out2}"
    );
    assert_eq!(
        out2.trim_end().lines().last(),
        Some("Setup complete."),
        "opting out of telemetry must never block Setup complete: {out2}"
    );
    let tel2 = telemetry_file_path(&m2.home);
    assert_eq!(fs::read_to_string(&tel2).unwrap(), "{\"enabled\":false}\n");
    assert_eq!(
        fs::metadata(&tel2).unwrap().permissions().mode() & 0o777,
        0o600
    );
    assert!(!is_telemetry_enabled(&BTreeMap::new(), &m2.home));

    // Verify exact PUT calls to PDD Cloud.
    {
        let calls = srv.calls.lock().unwrap();
        assert_eq!(calls.len(), 2, "{calls:?}");
        assert!(calls[0]
            .0
            .starts_with("PUT /v2/runtime/telemetry-preferences "));
        assert!(calls[0].1.contains("Bearer gho_setup_4329"));
        assert!(calls[0].2.contains("\"agent_timing_opt_out\":false"));
        assert!(calls[1]
            .0
            .starts_with("PUT /v2/runtime/telemetry-preferences "));
        assert!(calls[1].1.contains("Bearer gho_setup_4329"));
        assert!(calls[1].2.contains("\"agent_timing_opt_out\":true"));
    }

    // 3. Re-running interactive setup when telemetry.json already has false does NOT re-prompt or overwrite.
    let calls_before = srv.count();
    let (code3, out3, err3) = run_setup_case(&m2, &env2, true, false, false, "n\n\n");
    assert_eq!(code3, 0, "stderr={err3}\nstdout={out3}");
    assert!(!out3.contains("recommended: on)? [Y/n]"), "{out3}");
    assert!(
        out3.contains(
            "Coding-agent timing telemetry: off (from ~/.pdd/telemetry.json; change anytime with `pdd telemetry on`)."
        ),
        "{out3}"
    );
    assert_eq!(fs::read_to_string(&tel2).unwrap(), "{\"enabled\":false}\n");
    assert_eq!(srv.count(), calls_before);

    // 4. Answering `y` while signed out saves locally with zero cloud calls; PDD_TELEMETRY=0 notes shell override.
    let m3 = Machine::new();
    m3.ready();
    let mut env3 = m3.env();
    env3.insert("PDD_TELEMETRY".to_string(), "0".to_string());
    env3.insert("PDD_ACCOUNTS_URL".to_string(), srv.url.clone());
    // Replies: MCP (n), Prompt Space (Enter), Telemetry (y)
    let (code4, out4, err4) = run_setup_case(&m3, &env3, true, false, false, "n\n\ny\n");
    assert_eq!(code4, 0, "stderr={err4}\nstdout={out4}");
    assert!(
        out4.contains("Coding-agent timing telemetry: on (saved in ~/.pdd/telemetry.json; change anytime with `pdd telemetry off`)."),
        "{out4}"
    );
    assert!(
        out4.contains(
            "Note: PDD_TELEMETRY env var currently overrides this setting to off for this shell."
        ),
        "{out4}"
    );
    assert_eq!(
        fs::read_to_string(telemetry_file_path(&m3.home)).unwrap(),
        "{\"enabled\":true}\n"
    );
    assert_eq!(srv.count(), calls_before);
}

#[cfg(unix)]
#[test]
fn noninteractive_yes_ci_eof_update_and_symlink_fail_closed() {
    let _serial = serial();
    let srv = MockCloud::start();

    // 1. `--yes` non-interactive default on, no file write, no prompt, no cloud call.
    let m1 = Machine::new();
    m1.ready();
    let mut env1 = m1.env();
    env1.insert("GH_TOKEN".to_string(), "gho_setup_4329".to_string());
    env1.insert("PDD_ACCOUNTS_URL".to_string(), srv.url.clone());
    let (code, out, err) = run_setup_case(&m1, &env1, false, true, false, "");
    assert_eq!(code, 0, "stderr={err}\nstdout={out}");
    assert!(!out.contains("[Y/n]"), "{out}");
    assert!(
        out.contains("Coding-agent timing telemetry: on (default;"),
        "{out}"
    );
    assert!(!telemetry_file_path(&m1.home).exists());
    assert_eq!(srv.count(), 0);

    // 2. `--yes` with PDD_TELEMETRY=0 respects env precedence without writing.
    let mut env_off = env1.clone();
    env_off.insert("PDD_TELEMETRY".to_string(), "0".to_string());
    let (code_env, out_env, _) = run_setup_case(&m1, &env_off, false, true, false, "");
    assert_eq!(code_env, 0);
    assert!(!out_env.contains("[Y/n]"), "{out_env}");
    assert!(
        out_env.contains("Coding-agent timing telemetry: off (from PDD_TELEMETRY;"),
        "{out_env}"
    );
    assert!(!telemetry_file_path(&m1.home).exists());
    assert_eq!(srv.count(), 0);

    // 3. `--yes` respects existing ~/.pdd/telemetry.json opt-out without overwriting.
    fs::create_dir_all(m1.home.join(".pdd")).unwrap();
    fs::write(telemetry_file_path(&m1.home), "{\"enabled\":false}\n").unwrap();
    let (code_file, out_file, _) = run_setup_case(&m1, &env1, false, true, false, "");
    assert_eq!(code_file, 0);
    assert!(
        out_file.contains("Coding-agent timing telemetry: off (from ~/.pdd/telemetry.json;"),
        "{out_file}"
    );
    assert_eq!(
        fs::read_to_string(telemetry_file_path(&m1.home)).unwrap(),
        "{\"enabled\":false}\n"
    );
    assert_eq!(srv.count(), 0);

    // 4. Interactive EOF never hangs, writes nothing, makes 0 cloud calls.
    let m2 = Machine::new();
    m2.ready();
    let mut env2 = m2.env();
    env2.insert("GH_TOKEN".to_string(), "gho_setup_4329".to_string());
    env2.insert("PDD_ACCOUNTS_URL".to_string(), srv.url.clone());
    // Replies end right before telemetry prompt (EOF).
    let (code_eof, out_eof, err_eof) = run_setup_case(&m2, &env2, true, false, false, "n\n\n");
    assert_eq!(code_eof, 0, "stderr={err_eof}\nstdout={out_eof}");
    assert!(!telemetry_file_path(&m2.home).exists());
    assert_eq!(srv.count(), 0);

    // 5. `--update` skips telemetry prompt and writes nothing.
    let (code_upd, out_upd, err_upd) = run_setup_case(&m2, &env2, true, false, true, "");
    assert_eq!(code_upd, 0, "stderr={err_upd}\nstdout={out_upd}");
    assert!(
        !out_upd.contains("Share anonymous active timing stats"),
        "{out_upd}"
    );
    assert!(!telemetry_file_path(&m2.home).exists());
    assert_eq!(srv.count(), 0);

    // 6. Symlinked ~/.pdd/telemetry.json fails closed with exit 1 and zero cloud calls.
    let m3 = Machine::new();
    m3.ready();
    let mut env3 = m3.env();
    env3.insert("GH_TOKEN".to_string(), "gho_setup_4329".to_string());
    env3.insert("PDD_ACCOUNTS_URL".to_string(), srv.url.clone());
    let outside = m3.home.join("secret.txt");
    fs::write(&outside, "untouched\n").unwrap();
    fs::create_dir_all(m3.home.join(".pdd")).unwrap();
    std::os::unix::fs::symlink(&outside, telemetry_file_path(&m3.home)).unwrap();
    let (code_sym, _out_sym, err_sym) = run_setup_case(&m3, &env3, true, false, false, "n\n\nn\n");
    assert_eq!(code_sym, 1);
    assert!(err_sym.contains("symlink"), "stderr={err_sym}");
    assert_eq!(fs::read_to_string(&outside).unwrap(), "untouched\n");
    assert_eq!(srv.count(), 0);
}
