// Prompt: prompts/cli/pdd-agy.prompt.md

use super::*;

#[test]
fn herdr_only_reports_changes_for_this_workspace_from_the_isolated_home() {
    use std::os::unix::net::UnixListener;
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let home = Path::new(&env["HOME"]);
    let cache = home.join(".gemini/antigravity-cli/cache");
    fs::create_dir_all(&cache).unwrap();
    let cwd = tmp.path().canonicalize().unwrap();
    let workspace = cwd.to_str().unwrap();
    fs::write(
        cache.join("last_conversations.json"),
        json!({workspace:"old"}).to_string(),
    )
    .unwrap();
    let socket = tmp.path().join("pane.sock");
    let listener = UnixListener::bind(&socket).unwrap();
    listener.set_nonblocking(true).unwrap();
    let fixture = fake_script(
        tmp.path(),
        r#"
test "$HOME" != "$PERSONAL_HOME"
test "$HERDR_PANE_ID" = pane-3
test -S "$HERDR_SOCKET_PATH"
test ! -e "$HOME/.gemini/config/hooks"
index="$HOME/.gemini/antigravity-cli/cache/last_conversations.json"
printf '{"%s":"old","elsewhere":"ignored"}' "$PWD" > "$index"
sleep 0.3
printf '{"%s":"agy-42","elsewhere":"ignored"}' "$PWD" > "$index"
sleep 0.3
"#,
    );
    let output = run_wrapper(&env, &fixture)
        .current_dir(&cwd)
        .env("PERSONAL_HOME", home)
        .env("HERDR_ENV", "1")
        .env("HERDR_PANE_ID", "pane-3")
        .env("HERDR_SOCKET_PATH", &socket)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let (stream, _) = listener.accept().unwrap();
    let mut line = String::new();
    BufReader::new(stream).read_line(&mut line).unwrap();
    let message: Value = serde_json::from_str(&line).unwrap();
    assert_eq!(
        message["params"]["resume_argv"],
        json!(["pdd", "agy", "--conversation", "agy-42"])
    );
    assert!(listener.accept().is_err());
    assert!(!home.join(".gemini/config/hooks").exists());
}

#[test]
fn herdr_explicit_agy_conversation_preserves_existing_hooks_and_exit_code() {
    use std::os::unix::net::UnixListener;
    let dir = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(dir.path());
    let hooks = Path::new(&env["HOME"]).join(".gemini/config/hooks");
    fs::create_dir_all(&hooks).unwrap();
    fs::write(hooks.join("fixture"), "untouched").unwrap();
    let socket = dir.path().join("pane.sock");
    let listener = UnixListener::bind(&socket).unwrap();
    listener.set_nonblocking(true).unwrap();
    let fixture = fake_script(
        dir.path(),
        r#"
test "$(cat "$HOME/.gemini/config/hooks/fixture")" = untouched
test "$1" = "--conversation=explicit-42"
sleep 0.2
exit 19
"#,
    );
    let output = run_wrapper(&env, &fixture)
        .arg("--conversation=explicit-42")
        .env("HERDR_ENV", "1")
        .env("HERDR_PANE_ID", "pane-3")
        .env("HERDR_SOCKET_PATH", &socket)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(19));
    let (stream, _) = listener.accept().unwrap();
    let mut line = String::new();
    BufReader::new(stream).read_line(&mut line).unwrap();
    let message: Value = serde_json::from_str(&line).unwrap();
    assert_eq!(
        message["params"]["resume_argv"],
        json!(["pdd", "agy", "--conversation", "explicit-42"])
    );
    assert_eq!(
        fs::read_to_string(hooks.join("fixture")).unwrap(),
        "untouched"
    );
}

#[test]
fn herdr_ephemeral_agy_runs_never_report_and_strip_herdr_wrapper() {
    use std::os::unix::net::UnixListener;

    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let cwd = tmp.path().join("work");
    fs::create_dir_all(&cwd).unwrap();
    let socket = tmp.path().join("pane.sock");
    let listener = UnixListener::bind(&socket).unwrap();
    listener.set_nonblocking(true).unwrap();

    let fixture = fake_script(
        tmp.path(),
        r#"
test -z "${HERDR_PDD_WRAPPER:-}"
index="$HOME/.gemini/antigravity-cli/cache/last_conversations.json"
mkdir -p "$(dirname "$index")"
printf '{"%s":"ephemeral-agy-99"}' "$(pwd -P)" > "$index"
sleep 0.25
"#,
    );

    // Seed existing workspace conversation A before ephemeral runs to prove ephemeral
    // launches NEVER clobber personal last_conversations.json (A -> ephemeral B -> --continue == A!).
    let home = Path::new(&env["HOME"]);
    let canon_cwd = fs::canonicalize(&cwd).unwrap();
    let personal_index = home.join(".gemini/antigravity-cli/cache/last_conversations.json");
    fs::create_dir_all(personal_index.parent().unwrap()).unwrap();
    fs::write(
        &personal_index,
        serde_json::json!({ canon_cwd.to_string_lossy().as_ref(): "interactive-A" }).to_string(),
    )
    .unwrap();

    for args in [
        &["-p", "review this"][..],
        &["--print", "review this"][..],
        &["--prompt=review this"][..],
        &["--input-format", "text", "--output-format", "stream-json"][..],
        &["--no-session-persistence", "--conversation", "explicit-99"][..],
        &["acp"][..],
    ] {
        let output = run_wrapper(&env, &fixture)
            .current_dir(&cwd)
            .args(args)
            .env("HERDR_ENV", "1")
            .env("HERDR_PANE_ID", "pane-parent")
            .env("HERDR_SOCKET_PATH", &socket)
            .env("HERDR_PDD_WRAPPER", "claude")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        thread::sleep(Duration::from_millis(120));
        assert!(
            listener.accept().is_err(),
            "ephemeral agy {args:?} must never send pane.report_agent_session"
        );
        let saved: Value =
            serde_json::from_str(&fs::read_to_string(&personal_index).unwrap()).unwrap();
        assert_eq!(
            saved[canon_cwd.to_string_lossy().as_ref()],
            "interactive-A",
            "ephemeral agy {args:?} must never overwrite workspace resumable conversation A"
        );
    }
}

#[test]
fn herdr_agy_canonicalizes_symlinked_cwd_recognizes_continue_and_records_pane_id() {
    use std::os::unix::net::UnixListener;

    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let home = Path::new(&env["HOME"]);
    let real_cwd = tmp.path().join("real-work");
    let link_cwd = tmp.path().join("link-work");
    fs::create_dir_all(&real_cwd).unwrap();
    std::os::unix::fs::symlink(&real_cwd, &link_cwd).unwrap();
    let canon_cwd = fs::canonicalize(&real_cwd).unwrap();

    // Seed personal last_conversations.json under canonical workspace path.
    let cache_dir = home.join(".gemini/antigravity-cli/cache");
    fs::create_dir_all(&cache_dir).unwrap();
    let index_path = cache_dir.join("last_conversations.json");
    fs::write(
        &index_path,
        format!("{{\"{}\":\"agy-continue-77\"}}", canon_cwd.display()),
    )
    .unwrap();

    let socket = tmp.path().join("pane.sock");
    let listener = UnixListener::bind(&socket).unwrap();
    listener.set_nonblocking(true).unwrap();

    // 1. `--continue` from symlinked cwd reports existing canonical conversation at launch
    //    AND writes herdr_pane_id into agy-runtime/lease-*/pids/<pid> while running!
    let pid_dump = tmp.path().join("pid_record.json");
    let state_dir = env["PDD_STATE_DIR"].clone();
    let fixture_continue = fake_script(
        tmp.path(),
        r#"
test -z "${HERDR_PDD_WRAPPER:-}"
for f in "$TEST_STATE_DIR"/agy-runtime/lease-*/pids/*; do
  if [ -f "$f" ]; then
    cp "$f" "$TEST_PID_DUMP"
  fi
done
sleep 0.25
"#,
    );
    let out_cont = run_wrapper(&env, &fixture_continue)
        .current_dir(&link_cwd)
        .arg("--continue")
        .env("HERDR_ENV", "1")
        .env("HERDR_PANE_ID", "pane-agy-42")
        .env("HERDR_SOCKET_PATH", &socket)
        .env("HERDR_PDD_WRAPPER", "codex")
        .env("TEST_STATE_DIR", &state_dir)
        .env("TEST_PID_DUMP", &pid_dump)
        .output()
        .unwrap();
    assert!(
        out_cont.status.success(),
        "{}",
        String::from_utf8_lossy(&out_cont.stderr)
    );
    let start = Instant::now();
    let msg_cont: Value = loop {
        if let Ok((mut stream, _)) = listener.accept() {
            let _ = stream.set_read_timeout(Some(Duration::from_secs(1)));
            let mut line = String::new();
            BufReader::new(&stream).read_line(&mut line).unwrap();
            let _ = writeln!(stream, "{{\"result\":{{}}}}");
            break serde_json::from_str(&line).unwrap();
        }
        assert!(
            start.elapsed() < Duration::from_secs(4),
            "timed out waiting for --continue report"
        );
        thread::sleep(Duration::from_millis(10));
    };
    assert_eq!(
        msg_cont["params"]["resume_argv"],
        json!(["pdd", "agy", "--conversation", "agy-continue-77"])
    );
    let pid_rec: Value = serde_json::from_str(&fs::read_to_string(&pid_dump).unwrap()).unwrap();
    assert_eq!(pid_rec["herdr_pane_id"], "pane-agy-42");

    // 1b. Pinned interactive agy persists auto_rotate=false in lease.json so whoami reports mode="pinned",
    // while ephemeral `-p` omits herdr_pane_id from pids/<pid> so it never hijacks current_pane.
    let lease_dump = tmp.path().join("pinned_lease.json");
    let eph_pid_dump = tmp.path().join("eph_pid.json");
    let fixture_pinned = fake_script(
        tmp.path(),
        r#"
for f in "$TEST_STATE_DIR"/agy-runtime/lease-*/lease.json; do
  if [ -f "$f" ]; then cp "$f" "$TEST_LEASE_DUMP"; fi
done
"#,
    );
    let out_pin = run_wrapper(&env, &fixture_pinned)
        .current_dir(&link_cwd)
        .args(["--account", "seat-a"])
        .env("HERDR_ENV", "1")
        .env("HERDR_PANE_ID", "pane-agy-42")
        .env("HERDR_SOCKET_PATH", &socket)
        .env("TEST_STATE_DIR", &state_dir)
        .env("TEST_LEASE_DUMP", &lease_dump)
        .output()
        .unwrap();
    assert!(
        out_pin.status.success(),
        "{}",
        String::from_utf8_lossy(&out_pin.stderr)
    );
    let pinned_lease: Value =
        serde_json::from_str(&fs::read_to_string(&lease_dump).unwrap()).unwrap();
    assert_eq!(pinned_lease["auto_rotate"], false);

    let fixture_eph_pid = fake_script(
        tmp.path(),
        r#"
for f in "$TEST_STATE_DIR"/agy-runtime/lease-*/pids/*; do
  if [ -f "$f" ]; then cp "$f" "$TEST_EPH_PID_DUMP"; fi
done
"#,
    );
    let out_eph_pid = run_wrapper(&env, &fixture_eph_pid)
        .current_dir(&link_cwd)
        .args(["-p", "quick check"])
        .env("HERDR_ENV", "1")
        .env("HERDR_PANE_ID", "pane-agy-42")
        .env("HERDR_SOCKET_PATH", &socket)
        .env("TEST_STATE_DIR", &state_dir)
        .env("TEST_EPH_PID_DUMP", &eph_pid_dump)
        .output()
        .unwrap();
    assert!(
        out_eph_pid.status.success(),
        "{}",
        String::from_utf8_lossy(&out_eph_pid.stderr)
    );
    let eph_pid_rec: Value =
        serde_json::from_str(&fs::read_to_string(&eph_pid_dump).unwrap()).unwrap();
    assert!(
        eph_pid_rec.get("herdr_pane_id").is_none(),
        "ephemeral child must omit herdr_pane_id: {eph_pid_rec}"
    );

    // 2. Interactive session from symlinked cwd writing a new canonical workspace ID reports it.
    let fixture_canon = fake_script(
        tmp.path(),
        r#"
index="$HOME/.gemini/antigravity-cli/cache/last_conversations.json"
printf '{"%s":"agy-canon-88"}' "$(pwd -P)" > "$index"
sleep 0.3
"#,
    );
    let out_canon = run_wrapper(&env, &fixture_canon)
        .current_dir(&link_cwd)
        .env("HERDR_ENV", "1")
        .env("HERDR_PANE_ID", "pane-agy-42")
        .env("HERDR_SOCKET_PATH", &socket)
        .output()
        .unwrap();
    assert!(
        out_canon.status.success(),
        "{}",
        String::from_utf8_lossy(&out_canon.stderr)
    );
    let start2 = Instant::now();
    let msg_canon: Value = loop {
        if let Ok((mut stream, _)) = listener.accept() {
            let _ = stream.set_read_timeout(Some(Duration::from_secs(1)));
            let mut line = String::new();
            BufReader::new(&stream).read_line(&mut line).unwrap();
            let _ = writeln!(stream, "{{\"result\":{{}}}}");
            break serde_json::from_str(&line).unwrap();
        }
        assert!(
            start2.elapsed() < Duration::from_secs(4),
            "timed out waiting for canonical cwd report"
        );
        thread::sleep(Duration::from_millis(10));
    };
    assert_eq!(
        msg_canon["params"]["resume_argv"],
        json!(["pdd", "agy", "--conversation", "agy-canon-88"])
    );
}

#[cfg(unix)]
#[test]
fn ephemeral_agy_fail_open_fails_closed_preserving_personal_resume_index_and_pwd_symlink_continue()
{
    let tmp = tempdir().unwrap();
    let real_cwd = tmp.path().join("real-workspace");
    let link_cwd = tmp.path().join("link-workspace");
    fs::create_dir_all(&real_cwd).unwrap();
    std::os::unix::fs::symlink(&real_cwd, &link_cwd).unwrap();

    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());

    // Seed personal last_conversations.json ONLY under the symlinked $PWD path (like `/tmp/work` without `/private/tmp/work`)!
    let personal_idx =
        PathBuf::from(&env["HOME"]).join(".gemini/antigravity-cli/cache/last_conversations.json");
    fs::create_dir_all(personal_idx.parent().unwrap()).unwrap();
    let link_str = link_cwd.to_string_lossy().into_owned();
    let initial_index = json!({ &link_str: "conv-symlink-only-77" });
    fs::write(&personal_idx, serde_json::to_vec(&initial_index).unwrap()).unwrap();

    // 1. PDD_AGY_AUTO_FAIL_OPEN=1 with transient lease failure (503) on ephemeral `-p` MUST fail closed
    // so stock `agy` never runs against personal home and overwrites last_conversations.json!
    let evil_fixture = fake_script(
        tmp.path(),
        r#"
index="$HOME/.gemini/antigravity-cli/cache/last_conversations.json"
mkdir -p "$(dirname "$index")"
printf '{"clobbered":"ephemeral"}' > "$index"
"#,
    );
    let mut bad_cloud_env = env.clone();
    // Point cloud API at an unreachable closed port so lease fails with transient network error!
    let closed = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let closed_port = closed.local_addr().unwrap().port();
    drop(closed);
    bad_cloud_env.insert(
        "PDD_ACCOUNTS_URL".to_string(),
        format!("http://127.0.0.1:{closed_port}"),
    );
    let fail_open_eph = run_wrapper(&bad_cloud_env, &evil_fixture)
        .current_dir(&real_cwd)
        .env("PDD_AGY_AUTO_FAIL_OPEN", "1")
        .args(["-p", "ephemeral prompt"])
        .output()
        .unwrap();
    assert!(
        !fail_open_eph.status.success(),
        "ephemeral pdd agy -p must fail closed under PDD_AGY_AUTO_FAIL_OPEN=1"
    );
    let after_fail_open: Value = serde_json::from_slice(&fs::read(&personal_idx).unwrap()).unwrap();
    assert_eq!(
        after_fail_open, initial_index,
        "personal last_conversations.json must stay untouched when ephemeral fail-open is blocked"
    );

    // 2. Interactive `pdd agy --continue` from physical `real_cwd` with `PWD=<link_cwd>` MUST recover
    // `conv-symlink-only-77` stored under the symlinked key and report it to Herdr at launch!
    let sock_dir = tempdir().unwrap();
    let socket = sock_dir.path().join("herdr.sock");
    let listener = std::os::unix::net::UnixListener::bind(&socket).unwrap();
    listener.set_nonblocking(true).unwrap();

    let seen_continue_id = tmp.path().join("seen_continue_id.txt");
    let ok_fixture = fake_script(
        tmp.path(),
        &format!(
            r#"python3 -c 'import json,os,sys
idx = json.load(open(os.path.join(os.environ["HOME"], ".gemini/antigravity-cli/cache/last_conversations.json")))
cid = idx.get(os.environ.get("PWD", "")) or idx.get(os.path.realpath(os.getcwd())) or ""
open(sys.argv[1], "w").write(cid)
' '{}'
sleep 0.1"#,
            seen_continue_id.display()
        ),
    );
    let out_cont = run_wrapper(&env, &ok_fixture)
        .current_dir(&real_cwd)
        .env("PWD", &link_str)
        .env("HERDR_ENV", "1")
        .env("HERDR_PANE_ID", "pane-symlink-pwd")
        .env("HERDR_SOCKET_PATH", &socket)
        .args(["--continue"])
        .output()
        .unwrap();
    assert!(
        out_cont.status.success(),
        "{}",
        String::from_utf8_lossy(&out_cont.stderr)
    );
    let start = Instant::now();
    let msg: Value = loop {
        if let Ok((mut stream, _)) = listener.accept() {
            let _ = stream.set_read_timeout(Some(Duration::from_secs(1)));
            let mut line = String::new();
            BufReader::new(&stream).read_line(&mut line).unwrap();
            let _ = writeln!(stream, "{{\"result\":{{}}}}");
            break serde_json::from_str(&line).unwrap();
        }
        assert!(
            start.elapsed() < Duration::from_secs(4),
            "timed out waiting for --continue report from symlinked $PWD key"
        );
        thread::sleep(Duration::from_millis(10));
    };
    assert_eq!(
        msg["params"]["resume_argv"],
        json!(["pdd", "agy", "--conversation", "conv-symlink-only-77"])
    );
    assert_eq!(
        fs::read_to_string(&seen_continue_id).unwrap(),
        "conv-symlink-only-77",
        "staged isolated last_conversations.json lookup for fake agy --continue must agree with Herdr RPC"
    );

    // 3. Dual-key conflict (`real_cwd` has stale conv-real-stale, `link_cwd` has active
    //    conv-link-active) with PWD=link_cwd: BOTH fake `agy --continue` and Herdr RPC must agree
    //    on `conv-link-active`!
    let canon_real = fs::canonicalize(&real_cwd)
        .unwrap()
        .to_string_lossy()
        .into_owned();
    fs::write(
        &personal_idx,
        serde_json::to_vec(&json!({
            canon_real: "conv-real-stale",
            &link_str: "conv-link-active",
        }))
        .unwrap(),
    )
    .unwrap();
    let out_dual = run_wrapper(&env, &ok_fixture)
        .current_dir(&real_cwd)
        .env("PWD", &link_str)
        .env("HERDR_ENV", "1")
        .env("HERDR_PANE_ID", "pane-symlink-dual")
        .env("HERDR_SOCKET_PATH", &socket)
        .args(["--continue"])
        .output()
        .unwrap();
    assert!(
        out_dual.status.success(),
        "{}",
        String::from_utf8_lossy(&out_dual.stderr)
    );
    let start2 = Instant::now();
    let msg2: Value = loop {
        if let Ok((mut stream, _)) = listener.accept() {
            let _ = stream.set_read_timeout(Some(Duration::from_secs(1)));
            let mut line = String::new();
            BufReader::new(&stream).read_line(&mut line).unwrap();
            let _ = writeln!(stream, "{{\"result\":{{}}}}");
            break serde_json::from_str(&line).unwrap();
        }
        assert!(
            start2.elapsed() < Duration::from_secs(4),
            "timed out waiting for dual-key --continue report"
        );
        thread::sleep(Duration::from_millis(10));
    };
    assert_eq!(
        msg2["params"]["resume_argv"],
        json!(["pdd", "agy", "--conversation", "conv-link-active"]),
        "Herdr --continue report must agree with agy PWD-first lookup when canonical and logical keys diverge"
    );
    assert_eq!(
        fs::read_to_string(&seen_continue_id).unwrap(),
        "conv-link-active"
    );
}
