use super::*;

#[test]
fn telemetry_cli_status_off_on_cloud_sync_offline_env_precedence_and_symlinks() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let stop = Arc::new(AtomicBool::new(false));
    let stop_srv = Arc::clone(&stop);
    let state_opt_out = Arc::new(Mutex::new(false));
    let state_srv = Arc::clone(&state_opt_out);
    let recorded = Arc::new(Mutex::new(Vec::<(String, String, String)>::new()));
    let rec_srv = Arc::clone(&recorded);
    listener.set_nonblocking(true).unwrap();

    let server_handle = thread::spawn(move || {
        while !stop_srv.load(Ordering::SeqCst) {
            match listener.accept() {
                Ok((mut stream, _)) => {
                    let _ = stream.set_nonblocking(false);
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
                    let mut buf = [0u8; 8192];
                    let n = stream.read(&mut buf).unwrap_or(0);
                    let raw = String::from_utf8_lossy(&buf[..n]).into_owned();
                    let first_line = raw.lines().next().unwrap_or("").to_string();
                    let auth = raw
                        .lines()
                        .find(|l| l.to_ascii_lowercase().starts_with("authorization:"))
                        .unwrap_or("")
                        .to_string();
                    let body = raw.split("\r\n\r\n").nth(1).unwrap_or("").to_string();
                    rec_srv
                        .lock()
                        .unwrap()
                        .push((first_line.clone(), auth, body.clone()));
                    let (status, resp_body) = if first_line
                        .starts_with("GET /v2/runtime/telemetry-preferences ")
                    {
                        let opt = *state_srv.lock().unwrap();
                        (
                            "200 OK",
                            json!({ "agent_timing_opt_out": opt, "updated_at": if opt { Value::String("2026-12-19T19:00:00Z".into()) } else { Value::Null } }).to_string(),
                        )
                    } else if first_line.starts_with("PUT /v2/runtime/telemetry-preferences ") {
                        let parsed: Value = serde_json::from_str(&body).unwrap_or(json!({}));
                        let opt = parsed["agent_timing_opt_out"].as_bool().unwrap();
                        *state_srv.lock().unwrap() = opt;
                        (
                            "200 OK",
                            json!({ "agent_timing_opt_out": opt, "updated_at": "2026-12-19T19:05:00Z" })
                                .to_string(),
                        )
                    } else {
                        ("404 Not Found", r#"{"error":"not_found"}"#.to_string())
                    };
                    let reply = format!(
                        "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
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

    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let state = tempdir().unwrap();
    let gh = pd_gh("alice", "gho_telemetry_tok");
    let accounts_url = format!("http://{addr}");

    let run_tel = |args: &[&str], with_gh: bool, extra_env: &[(&str, &str)]| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
        cmd.args(args)
            .current_dir(repo.path())
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", state.path())
            .env("PDD_ACCOUNTS_URL", &accounts_url)
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env_remove("PDD_TELEMETRY")
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN")
            .env_remove("PDD_RUNTIME_TOKEN")
            .env_remove("XDG_CONFIG_HOME");
        if with_gh {
            let path = format!(
                "{}:{}",
                gh.path().display(),
                std::env::var("PATH").unwrap_or_default()
            );
            cmd.env("PATH", path);
        } else {
            let empty_bin = tempdir().unwrap();
            cmd.env("PATH", empty_bin.path());
            // Keep temp dir alive until command finishes via output() below.
            for (k, v) in extra_env {
                cmd.env(k, v);
            }
            return cmd.output().unwrap();
        }
        for (k, v) in extra_env {
            cmd.env(k, v);
        }
        cmd.output().unwrap()
    };

    // 1. Default status is ON with 1-line privacy summary.
    let st = run_tel(&["telemetry", "status"], true, &[]);
    assert_eq!(
        st.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&st.stderr)
    );
    let st_out = String::from_utf8_lossy(&st.stdout);
    assert!(st_out.contains("Coding-agent timing sync: on"), "{st_out}");
    assert!(st_out.contains("Local: on (default)"), "{st_out}");
    assert!(st_out.contains("Cloud: on"), "{st_out}");
    assert!(
        st_out.contains(
            "Only active time numbers are shared — never code, prompt text, or file names."
        ),
        "{st_out}"
    );

    // 2. `pdd telemetry off --json` persists mode 0600 file and syncs PUT to PDD Cloud.
    let off = run_tel(&["telemetry", "off", "--json"], true, &[]);
    assert_eq!(
        off.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&off.stderr)
    );
    assert!(off.stderr.is_empty());
    let off_json: Value = serde_json::from_slice(&off.stdout).unwrap();
    assert_eq!(off_json["ok"], true);
    assert_eq!(off_json["action"], "off");
    assert_eq!(off_json["enabled"], false);
    assert_eq!(off_json["local_enabled"], false);
    assert_eq!(off_json["cloud"]["status"], "synced");
    assert_eq!(off_json["cloud"]["agent_timing_opt_out"], true);

    let tel_path = home.path().join(".pdd/telemetry.json");
    assert_eq!(
        fs::read_to_string(&tel_path).unwrap(),
        "{\"enabled\":false}\n"
    );
    assert_eq!(
        fs::metadata(&tel_path).unwrap().permissions().mode() & 0o777,
        0o600
    );

    // 3. `PDD_TELEMETRY=1` overrides local file for status, while `PDD_TELEMETRY=0` overrides `on`.
    let env_on = run_tel(
        &["telemetry", "status", "--json"],
        true,
        &[("PDD_TELEMETRY", "1")],
    );
    assert_eq!(env_on.status.code(), Some(0));
    let env_on_json: Value = serde_json::from_slice(&env_on.stdout).unwrap();
    assert_eq!(env_on_json["source"], "env");
    assert_eq!(env_on_json["env_override"], true);
    assert_eq!(env_on_json["local_enabled"], false);
    assert_eq!(env_on_json["cloud"]["status"], "off");

    // 4. `pdd telemetry on` re-enables both local and PDD Cloud.
    let on = run_tel(&["telemetry", "on", "--json"], true, &[]);
    assert_eq!(
        on.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&on.stderr)
    );
    let on_json: Value = serde_json::from_slice(&on.stdout).unwrap();
    assert_eq!(on_json["enabled"], true);
    assert_eq!(on_json["cloud"]["status"], "synced");
    assert_eq!(on_json["cloud"]["agent_timing_opt_out"], false);
    assert_eq!(
        fs::read_to_string(&tel_path).unwrap(),
        "{\"enabled\":true}\n"
    );

    let env_off = run_tel(
        &["telemetry", "status", "--json"],
        true,
        &[("PDD_TELEMETRY", "0")],
    );
    assert_eq!(env_off.status.code(), Some(0));
    let env_off_json: Value = serde_json::from_slice(&env_off.stdout).unwrap();
    assert_eq!(env_off_json["enabled"], false);
    assert_eq!(env_off_json["source"], "env");
    assert_eq!(env_off_json["env_override"], true);

    // 5. Signed-out `pdd telemetry off` succeeds locally with zero HTTP calls.
    let calls_before = recorded.lock().unwrap().len();
    let offline = run_tel(&["telemetry", "off"], false, &[]);
    assert_eq!(
        offline.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&offline.stderr)
    );
    let off_txt = String::from_utf8_lossy(&offline.stdout);
    assert!(
        off_txt.contains("Coding-agent timing sync: off"),
        "{off_txt}"
    );
    assert!(off_txt.contains("PDD Cloud: signed out"), "{off_txt}");
    assert_eq!(
        recorded.lock().unwrap().len(),
        calls_before,
        "signed-out off must make 0 HTTP calls"
    );

    // 6. Symlinked telemetry.json fails closed with exit 1 without touching target.
    let outside = home.path().join("outside.txt");
    fs::write(&outside, "secret").unwrap();
    fs::remove_file(&tel_path).unwrap();
    std::os::unix::fs::symlink(&outside, &tel_path).unwrap();
    let sym_out = run_tel(&["telemetry", "off"], false, &[]);
    assert_eq!(sym_out.status.code(), Some(1));
    assert!(sym_out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&sym_out.stderr).contains("symlink"));
    assert_eq!(fs::read_to_string(&outside).unwrap(), "secret");

    // 7. Unknown subcommand exits 2; `--help` exits 0 within 79 columns.
    let bad = run_tel(&["telemetry", "bogus"], false, &[]);
    assert_eq!(bad.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&bad.stderr).contains("pdd telemetry --help"));

    let help = run_tel(&["telemetry", "--help"], false, &[]);
    assert_eq!(help.status.code(), Some(0));
    let help_txt = String::from_utf8_lossy(&help.stdout);
    assert!(
        help_txt.contains("Usage: pdd telemetry [status|on|off] [--json]"),
        "{help_txt}"
    );
    for line in help_txt.lines() {
        assert!(line.chars().count() <= 79, "help line >79 cols: {line}");
    }

    stop.store(true, Ordering::SeqCst);
    server_handle.join().unwrap();

    // Verify bearer token was attached on authenticated cloud calls.
    let reqs = recorded.lock().unwrap();
    assert!(reqs.iter().any(|(l, a, b)| {
        l.starts_with("PUT /v2/runtime/telemetry-preferences ")
            && a.contains("Bearer gho_telemetry_tok")
            && b.contains("\"agent_timing_opt_out\":true")
    }));
    assert!(reqs.iter().any(|(l, a, b)| {
        l.starts_with("PUT /v2/runtime/telemetry-preferences ")
            && a.contains("Bearer gho_telemetry_tok")
            && b.contains("\"agent_timing_opt_out\":false")
    }));
}
