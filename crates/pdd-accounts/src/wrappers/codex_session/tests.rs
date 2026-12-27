// Prompt: prompts/cli/pdd-codex.prompt.md

#[cfg(unix)]
use super::symlink;
use super::*;
use super::{
    codex_heartbeat_record, has_live_codex_holder_for_lease, invalidate_shared_codex_lease,
    shared_codex_runtime_dir_path, write_codex_pid_record,
};
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

#[test]
fn codex_late_heartbeat_cannot_refresh_or_invalidate_a_replacement() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("lease.json");
    fs::write(&path, r#"{"lease_id":"fixture-new"}"#).unwrap();
    assert!(codex_heartbeat_record(&path, "fixture-old", "fixture-old").is_none());
    assert!(codex_heartbeat_record(&path, "fixture-old", "fixture-new").is_none());
    assert!(codex_heartbeat_record(&path, "fixture-new", "fixture-new").is_some());
}

#[test]
fn write_codex_pid_record_with_herdr_records_pane_id_even_when_hooks_failed() {
    let dir = tempfile::tempdir().unwrap();
    let pids = dir.path().join("pids");
    fs::create_dir_all(&pids).unwrap();
    write_codex_pid_record_with_herdr(
        &pids,
        4242,
        1_700_000_000_000,
        Some("lse_codex_1"),
        false,
        Some("pane-malformed-hooks"),
    )
    .unwrap();
    let rec: Value = serde_json::from_str(&fs::read_to_string(pids.join("4242")).unwrap()).unwrap();
    assert_eq!(rec["herdr_pane_id"], "pane-malformed-hooks");
    assert!(rec.get("herdr").is_none());
}

#[test]
fn codex_pid_lease_matching_distinguishes_lease_holders_and_legacy_files() {
    let temp = tempfile::tempdir().unwrap();
    let pids = temp.path().join("pids");
    fs::create_dir_all(&pids).unwrap();
    write_codex_pid_record(&pids, 100, 1_800_000_000_000, Some("lease-a")).unwrap();
    write_codex_pid_record(&pids, 200, 1_800_000_000_000, Some("lease-b")).unwrap();
    fs::write(pids.join("300"), r#"{"pid":300}"#).unwrap();

    assert!(has_live_codex_holder_for_lease(
        &pids,
        &[100, 200],
        Some(999),
        "lease-a",
        None
    ));
    assert!(!has_live_codex_holder_for_lease(
        &pids,
        &[100],
        Some(999),
        "lease-b",
        None
    ));
    assert!(!has_live_codex_holder_for_lease(
        &pids,
        &[100],
        Some(100),
        "lease-a",
        None
    ));
    // Legacy PID file without lease_id remains compatible.
    assert!(has_live_codex_holder_for_lease(
        &pids,
        &[300],
        Some(999),
        "lease-b",
        None
    ));
}

#[test]
fn invalidate_shared_codex_lease_preserves_live_sibling_auth_and_refuses_symlinks() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("codex-runtime");
    let env = BTreeMap::from([(
        "PDD_CODEX_RUNTIME_ROOT".to_string(),
        root.display().to_string(),
    )]);

    // Missing runtime root is a no-op and creates nothing.
    invalidate_shared_codex_lease(&env).unwrap();
    assert!(!root.exists());

    let shared = shared_codex_runtime_dir_path(&env, None, None);
    let pids = shared.join("pids");
    fs::create_dir_all(&pids).unwrap();
    #[cfg(unix)]
    {
        fs::set_permissions(&root, fs::Permissions::from_mode(0o700)).unwrap();
        fs::set_permissions(&shared, fs::Permissions::from_mode(0o700)).unwrap();
        fs::set_permissions(&pids, fs::Permissions::from_mode(0o700)).unwrap();
    }
    let lease_path = shared.join("lease.json");
    let auth_path = shared.join("auth.json");
    fs::write(&lease_path, json!({"lease_id":"lease-a"}).to_string()).unwrap();
    fs::write(
        &auth_path,
        json!({"tokens":{"access_token":"pddg_a"}}).to_string(),
    )
    .unwrap();

    // With a live sibling PID, lease.json is cleared while auth.json stays intact.
    let live_pid = std::process::id();
    write_codex_pid_record(&pids, live_pid, 1_800_000_000_000, Some("lease-a")).unwrap();
    invalidate_shared_codex_lease(&env).unwrap();
    assert!(!lease_path.exists());
    assert!(auth_path.exists());

    // With no live PIDs, both lease.json and auth.json are removed.
    fs::remove_file(pids.join(live_pid.to_string())).unwrap();
    fs::write(&lease_path, json!({"lease_id":"lease-a"}).to_string()).unwrap();
    invalidate_shared_codex_lease(&env).unwrap();
    assert!(!lease_path.exists());
    assert!(!auth_path.exists());

    // A symlinked lease.json is refused without removing the target.
    #[cfg(unix)]
    {
        let outside = temp.path().join("outside.json");
        fs::write(&outside, r#"{"keep":true}"#).unwrap();
        symlink(&outside, &lease_path).unwrap();
        let err = invalidate_shared_codex_lease(&env).unwrap_err();
        assert_eq!(err.code(), "symlink_refused");
        assert!(outside.exists());
    }
}

#[test]
fn herdr_resume_skips_known_options_and_never_uses_picker_prompts() {
    for (args, expected) in [
        ("resume codex-42", Some("codex-42")),
        (
            "resume --model example --cd=/tmp codex-42 message",
            Some("codex-42"),
        ),
        ("resume --last message", None),
        ("resume --unknown value", None),
        ("resume -- message", None),
        ("exec resume codex-42", None),
    ] {
        let args: Vec<_> = args.split_whitespace().map(str::to_owned).collect();
        assert_eq!(inspect_codex_invocation(&args).resume_id(), expected);
    }
}

#[test]
fn shared_codex_release_defers_writeback_until_last_live_holder_exits() {
    let tmp = tempfile::tempdir().unwrap();
    let user_codex = tmp.path().join("user-codex");
    let runtime_dir = tmp.path().join("pdd-codex-shared");
    let pids_dir = runtime_dir.join("pids");
    fs::create_dir_all(&user_codex).unwrap();
    fs::create_dir_all(&pids_dir).unwrap();
    fs::create_dir_all(runtime_dir.join("agents")).unwrap();
    fs::write(runtime_dir.join("history.jsonl"), b"window-b-entry\n").unwrap();
    fs::write(runtime_dir.join("agents/draft.toml"), b"name = \"b\"\n").unwrap();

    // Window A (exiting synthetic pid) and Window B (live current process pid) share runtime_dir.
    let live_pid = std::process::id();
    let exiting_pid = live_pid.saturating_add(1_000_000);
    fs::write(pids_dir.join(exiting_pid.to_string()), b"{}").unwrap();
    fs::write(pids_dir.join(live_pid.to_string()), b"{}").unwrap();

    let env = BTreeMap::new();
    // Window A exits while Window B is still alive: must NOT move runtime files out from under Window B!
    let _ = release_shared_codex_session_for_lease(
        &runtime_dir,
        Some(&user_codex),
        exiting_pid,
        None,
        tmp.path(),
        &env,
        None,
    );
    assert!(
        runtime_dir.join("history.jsonl").is_file(),
        "Window A exiting must keep history.jsonl in shared runtime_dir for live Window B"
    );
    assert!(
        runtime_dir.join("agents/draft.toml").is_file(),
        "Window A exiting must keep agents/draft.toml in shared runtime_dir for live Window B"
    );
    assert!(!user_codex.join("history.jsonl").exists());

    // Window B (last live holder) exits: files ARE moved cleanly into user_codex!
    let _ = release_shared_codex_session_for_lease(
        &runtime_dir,
        Some(&user_codex),
        live_pid,
        None,
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(
        fs::read_to_string(user_codex.join("history.jsonl")).unwrap(),
        "window-b-entry\n"
    );
    assert_eq!(
        fs::read_to_string(user_codex.join("agents/draft.toml")).unwrap(),
        "name = \"b\"\n"
    );
}

#[test]
fn build_clean_codex_child_env_preserves_openai_api_key_and_strips_other_codex_keys() {
    let base = BTreeMap::from([
        ("OPENAI_API_KEY".into(), "sk-user-tool-key".into()),
        ("CODEX_API_KEY".into(), "strip-me".into()),
        ("CODEX_ACCESS_TOKEN".into(), "strip-me".into()),
        ("OPENAI_BASE_URL".into(), "https://override.invalid".into()),
        ("PDD_CODEX_GATEWAY_GRANT".into(), "strip-me".into()),
        ("CODEX_CONNECTORS_TOKEN".into(), "stale-connector".into()),
        ("PDD_TOKEN".into(), "strip-pdd-token".into()),
    ]);
    let rt = Path::new("/tmp/codex-rt-test");
    let cleaned = build_clean_codex_child_env(&base, rt, Some("pddg_lse_1_tok"));
    assert_eq!(
        cleaned.get("OPENAI_API_KEY").map(String::as_str),
        Some("sk-user-tool-key"),
        "ambient OPENAI_API_KEY must be preserved for child tools"
    );
    for stripped in [
        "CODEX_API_KEY",
        "CODEX_ACCESS_TOKEN",
        "OPENAI_BASE_URL",
        "PDD_CODEX_GATEWAY_GRANT",
        "PDD_TOKEN",
    ] {
        assert!(
            !cleaned.contains_key(stripped),
            "{stripped} must be stripped"
        );
    }
    assert_eq!(
        cleaned.get("CODEX_CONNECTORS_TOKEN").map(String::as_str),
        Some("pddg_lse_1_tok")
    );
}

#[cfg(unix)]
#[test]
fn activate_stable_herdr_hooks_handles_malformed_and_upgrades_legacy_personal_hooks() {
    let tmp = tempfile::tempdir().unwrap();
    let user_codex = tmp.path().join("user-codex");
    let runtime_dir = tmp.path().join("runtime-codex");
    fs::create_dir_all(&user_codex).unwrap();
    fs::create_dir_all(runtime_dir.join("pids")).unwrap();
    let user_hooks = user_codex.join("hooks.json");

    let mk_session = || CodexRuntimeSession {
        pinned: false,
        runtime_dir: runtime_dir.clone(),
        user_codex_home: user_codex.clone(),
        user_config_path: user_codex.join("config.toml"),
        pid: std::process::id(),
        lease_id: Some("lse_hook_test".to_string()),
        account_id: Some("acc_hook_test".to_string()),
        label: Some("hook-seat".to_string()),
        owner_login: Some("alice".to_string()),
        is_owner: Some(true),
        auto_rotate: true,
        seat_scoped_ids: false,
        native_backend_api: false,
        grant_token: "pddg_test".to_string(),
        reused: false,
        expires_at: None,
        backend_api_url: "https://api.invalid".to_string(),
        plan_type: Some("pro".to_string()),
        is_paid_credits: false,
        preferred_unavailable_fallback: None,
    };

    // 1. Malformed personal hooks.json: activation returns false, personal file stays untouched,
    //    AND `herdr_pane_id` is STILL recorded in `pids/<pid>` for `pdd accounts whoami`.
    fs::write(&user_hooks, b"{not valid json").unwrap();
    let session = mk_session();
    assert!(!activate_stable_herdr_hooks(
        &session,
        Some("pane-malformed")
    ));
    assert_eq!(fs::read(&user_hooks).unwrap(), b"{not valid json");
    let pid_rec: Value = serde_json::from_slice(
        &fs::read(runtime_dir.join("pids").join(session.pid().to_string())).unwrap(),
    )
    .unwrap();
    assert_eq!(pid_rec["herdr_pane_id"], "pane-malformed");
    assert!(pid_rec.get("herdr").is_none());

    // 2. Legacy personal PDD Herdr hook: upgraded in-memory in `<runtime>/hooks.json` so
    //    wrapper-PID ancestry check is enforced, while personal hooks.json stays untouched!
    let legacy_json = json!({
        "hooks": {
            "SessionStart": [{
                "hooks": [{"type": "command", "command": "'/legacy/pdd' codex --pdd-herdr-session-start &"}]
            }]
        }
    })
    .to_string();
    fs::write(&user_hooks, &legacy_json).unwrap();
    assert!(activate_stable_herdr_hooks(&session, Some("pane-legacy")));
    assert_eq!(
        fs::read_to_string(&user_hooks).unwrap(),
        legacy_json,
        "personal hooks.json must never be mutated"
    );
    let rt_hooks: Value =
        serde_json::from_slice(&fs::read(runtime_dir.join("hooks.json")).unwrap()).unwrap();
    let upgraded_cmd = rt_hooks["hooks"]["SessionStart"][0]["hooks"][0]["command"]
        .as_str()
        .unwrap();
    assert!(
        upgraded_cmd.contains("PDD_HERDR_HOOK_ANCESTORS"),
        "runtime overlay must upgrade legacy PDD hook to current ancestry-checking command: {upgraded_cmd}"
    );
    deactivate_stable_herdr_hooks(&session);
}
