// Prompt: prompts/cli/pdd-codex.prompt.md

use super::{HeartbeatConfig, HeartbeatHandle};
use std::collections::BTreeMap;
use std::fs;
use std::thread;
use std::time::{Duration, Instant};

#[test]
fn fixed_heartbeat_stops_when_the_shared_lease_changes() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("lease.json");
    fs::write(&path, r#"{"lease_id":"fixture-replacement"}"#).unwrap();
    let worker = HeartbeatHandle::start_for_current_lease(
        HeartbeatConfig {
            initial_lease_id: "fixture-original".to_string(),
            lease_path: path,
            runtime_dir: temp.path().to_owned(),
            shared: true,
            lock_name: ".lock".to_string(),
            lock_label: "fixture".to_string(),
            timeout_code: "runtime_lock_timeout".to_string(),
            interval_ms: 10,
            min_spacing_ratio: 0.0,
            jitter_cap_ms: 0,
            jitter_ratio: 0.0,
            heartbeat_timeout_ms: 100,
            cwd: temp.path().to_owned(),
            env: BTreeMap::from([("PDD_ACCOUNTS_URL".to_string(), "invalid-url".to_string())]),
        },
        |_, _| {},
        |_| {},
    );
    let thread = worker.thread.as_ref().unwrap();
    let deadline = Instant::now() + Duration::from_secs(2);
    while !thread.is_finished() && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(10));
    }
    assert!(
        thread.is_finished(),
        "older holder kept heartbeating the shared runtime"
    );
}

#[test]
fn misplaced_wrapper_flag_detection_and_formatting() {
    use super::{
        detect_misplaced_wrapper_flag, format_wrapper_flag_hint, parse_wrapper_leading_args,
        write_misplaced_wrapper_flag_hint, WrapperInvocation,
    };

    let s = |xs: &[&str]| xs.iter().map(|v| (*v).to_string()).collect::<Vec<_>>();

    assert_eq!(
        detect_misplaced_wrapper_flag(&s(&["--full-auto", "--account", "team-a"])),
        Some("--account <label>")
    );
    assert_eq!(
        detect_misplaced_wrapper_flag(&s(&["--full-auto", "--account=secret-123"])),
        Some("--account <label>")
    );
    assert_eq!(
        detect_misplaced_wrapper_flag(&s(&["--print", "--no-credits"])),
        Some("--no-credits")
    );
    assert_eq!(
        detect_misplaced_wrapper_flag(&s(&["--model", "opus", "--allow-credits"])),
        Some("--allow-credits")
    );
    assert_eq!(
        detect_misplaced_wrapper_flag(&s(&["--conversation", "c-1", "--pdd-help"])),
        Some("--pdd-help")
    );
    assert_eq!(
        detect_misplaced_wrapper_flag(&s(&["--full-auto", "--", "--account", "team-a"])),
        None
    );
    assert_eq!(
        detect_misplaced_wrapper_flag(&s(&["--", "--no-credits"])),
        None
    );
    assert_eq!(
        detect_misplaced_wrapper_flag(&s(&["--print", "--account-id", "123"])),
        None
    );

    assert_eq!(
        format_wrapper_flag_hint("codex", "--account <label>"),
        "Hint: put --account <label> right after pdd codex, before codex flags."
    );
    assert_eq!(
        format_wrapper_flag_hint("claude", "--no-credits"),
        "Hint: put --no-credits right after pdd claude, before claude flags."
    );
    assert_eq!(
        format_wrapper_flag_hint("agy", "--pdd-help"),
        "Hint: put --pdd-help right after pdd agy, before agy flags."
    );

    // Standalone mode consumes `--` after leading flags when followed by a known option;
    // tokens after that consumed separator must NOT be treated as misplaced flags.
    let standalone_sep = parse_wrapper_leading_args(
        &s(&["--no-credits", "--", "--account", "team-a"]),
        |tok| tok == "--account",
        "missing",
        "missing",
        "invalid_args",
        2,
        WrapperInvocation::Standalone,
    )
    .unwrap();
    assert_eq!(standalone_sep.rest_args(), &s(&["--account", "team-a"]));
    assert_eq!(standalone_sep.misplaced_wrapper_flag(), None);

    // Leading flag followed by tool flags with no misplaced wrapper flag produces None.
    let leading_only = parse_wrapper_leading_args(
        &s(&["--account", "team-a", "--full-auto"]),
        |_| false,
        "missing",
        "missing",
        "invalid_args",
        2,
        WrapperInvocation::Subcommand,
    )
    .unwrap();
    assert_eq!(leading_only.misplaced_wrapper_flag(), None);

    // Leading flag followed by tool flags AND another wrapper flag detects the misplaced one.
    let mixed = parse_wrapper_leading_args(
        &s(&["--no-credits", "--full-auto", "--account=secret"]),
        |_| false,
        "missing",
        "missing",
        "invalid_args",
        2,
        WrapperInvocation::Subcommand,
    )
    .unwrap();
    assert_eq!(mixed.misplaced_wrapper_flag(), Some("--account <label>"));

    let mut buf = Vec::new();
    write_misplaced_wrapper_flag_hint(&mut buf, "codex", Some("--account <label>"), 0, None, None);
    assert!(buf.is_empty(), "exit 0 must not print hint");

    write_misplaced_wrapper_flag_hint(
        &mut buf,
        "codex",
        Some("--account <label>"),
        127,
        Some("ENOENT"),
        None,
    );
    assert!(buf.is_empty(), "spawn error must not print hint");

    write_misplaced_wrapper_flag_hint(
        &mut buf,
        "codex",
        Some("--account <label>"),
        130,
        None,
        Some("SIGINT"),
    );
    assert!(buf.is_empty(), "signal exit must not print hint");

    write_misplaced_wrapper_flag_hint(&mut buf, "codex", Some("--account <label>"), 2, None, None);
    assert_eq!(
        String::from_utf8(buf).unwrap(),
        "Hint: put --account <label> right after pdd codex, before codex flags.\n"
    );
}

#[test]
fn heartbeat_seat_updates_handles_both_nested_and_top_level_account_id() {
    use super::heartbeat_seat_updates;
    use serde_json::{json, Value};
    // Shape A: nested account.account_id alongside seat metadata
    let nested_reply = json!({
        "lease_id": "lse_1",
        "account": {
            "account_id": "acc_nested_2",
            "label": "seat-b",
            "is_owner": false,
            "owner_login": "teammate-b"
        }
    });
    let nested_updates = heartbeat_seat_updates(Some("acc_1"), &nested_reply);
    assert_eq!(nested_updates["account_id"], "acc_nested_2");
    assert_eq!(nested_updates["label"], "seat-b");
    assert_eq!(nested_updates["is_owner"], false);
    assert_eq!(nested_updates["owner_login"], "teammate-b");

    // Shape B: top-level account_id with nested account metadata object (live gateway wire shape)
    let split_reply = json!({
        "lease_id": "lse_1",
        "account_id": "acc_split_2",
        "account": {
            "label": "seat-owner",
            "is_owner": true,
            "owner_login": null
        }
    });
    let split_updates = heartbeat_seat_updates(Some("acc_1"), &split_reply);
    assert_eq!(split_updates["account_id"], "acc_split_2");
    assert_eq!(split_updates["label"], "seat-owner");
    assert_eq!(split_updates["is_owner"], true);
    assert_eq!(split_updates["owner_login"], Value::Null);
}

#[test]
fn strip_pdd_env_and_herdr_wrapper_are_case_insensitive_on_windows() {
    let mut env = BTreeMap::from([
        ("Herdr_Pdd_Wrapper".to_string(), "agy".to_string()),
        ("Herdr_Pdd_Wrapper_Pid".to_string(), "4242".to_string()),
        ("pdd_token".to_string(), "secret".to_string()),
        ("PATH".to_string(), "/usr/bin".to_string()),
    ]);
    let stripped = crate::wrappers::session::strip_pdd_env_for_platform(&env, true);
    assert_eq!(
        stripped,
        BTreeMap::from([("PATH".to_string(), "/usr/bin".to_string())])
    );
    crate::wrappers::session::remove_env_key_for_platform(&mut env, "HERDR_PDD_WRAPPER", true);
    crate::wrappers::session::remove_env_key_for_platform(&mut env, "HERDR_PDD_WRAPPER_PID", true);
    assert!(!env.contains_key("Herdr_Pdd_Wrapper"));
    assert!(!env.contains_key("Herdr_Pdd_Wrapper_Pid"));
    assert!(env.contains_key("PATH"));

    let mut reporting_env = BTreeMap::from([
        ("Herdr_Pdd_Wrapper".to_string(), "codex".to_string()),
        ("Herdr_Pdd_Wrapper_Pid".to_string(), "4242".to_string()),
        ("herdr_env".to_string(), "1".to_string()),
        (
            "HERDR_SOCKET_PATH".to_string(),
            "/tmp/pane.sock".to_string(),
        ),
        ("Herdr_Pane_Id".to_string(), "pane-keep".to_string()),
        ("PATH".to_string(), "/usr/bin".to_string()),
    ]);
    assert_eq!(
        crate::wrappers::session::get_env_key_for_platform(&reporting_env, "HERDR_PANE_ID", true),
        Some("pane-keep")
    );
    assert_eq!(
        crate::wrappers::session::get_env_key_for_platform(&reporting_env, "HERDR_PANE_ID", false),
        None
    );
    crate::wrappers::session::remove_herdr_reporting_env_for_platform(&mut reporting_env, true);
    assert_eq!(
        reporting_env,
        BTreeMap::from([
            ("Herdr_Pane_Id".to_string(), "pane-keep".to_string()),
            ("PATH".to_string(), "/usr/bin".to_string()),
        ])
    );

    // sweep_live_pids must preserve `.herdr-owner` for live wrappers and sweep dead ones
    let tmp = tempfile::tempdir().unwrap();
    let pids_dir = tmp.path().join("pids");
    std::fs::create_dir_all(&pids_dir).unwrap();
    std::fs::write(pids_dir.join("111"), b"{}").unwrap();
    std::fs::write(pids_dir.join("111.herdr-owner"), b"222\n").unwrap();
    std::fs::write(pids_dir.join("999.herdr-owner"), b"888\n").unwrap();
    let live = crate::wrappers::session::sweep_live_pids(&pids_dir, false, &|p| p == 111);
    assert_eq!(live, vec![111]);
    assert!(pids_dir.join("111.herdr-owner").exists());
    assert!(!pids_dir.join("999.herdr-owner").exists());
}
