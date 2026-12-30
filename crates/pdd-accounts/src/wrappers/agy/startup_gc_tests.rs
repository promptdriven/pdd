// Prompt: prompts/cli/pdd-agy.prompt.md

use super::*;
use std::os::unix::fs::symlink;
use tempfile::tempdir;

#[test]
fn sweeps_dead_sessions_and_leases_while_preserving_live_current_and_symlinks() {
    let tmp = tempdir().unwrap();
    let runtime = tmp.path().join("agy-runtime");
    create_private_dir_atomic(&runtime, true).unwrap();

    let live_pid = 42_001u32;
    let dead_pid = 42_002u32;

    // 1. Dead session with session.json
    let dead_session_meta = runtime.join(format!("session-{}", Uuid::new_v4()));
    create_private_dir_atomic(&dead_session_meta, false).unwrap();
    write_json(
        &dead_session_meta.join(AGY_SESSION_METADATA_FILE),
        &AgySessionMetadata::new(tmp.path(), dead_pid),
    )
    .unwrap();

    // 2. Dead legacy session with membership.json only
    let dead_session_legacy = runtime.join(format!("session-{}", Uuid::new_v4()));
    create_private_dir_atomic(&dead_session_legacy, false).unwrap();
    write_json(
        &dead_session_legacy.join("membership.json"),
        &Membership {
            group: Uuid::new_v4(),
            lease_id: "lse_dead".into(),
            pid: dead_pid,
        },
    )
    .unwrap();

    // 3. Live session
    let live_session = runtime.join(format!("session-{}", Uuid::new_v4()));
    create_private_dir_atomic(&live_session, false).unwrap();
    write_json(
        &live_session.join(AGY_SESSION_METADATA_FILE),
        &AgySessionMetadata::new(tmp.path(), live_pid),
    )
    .unwrap();

    // 4. Currently starting session (must never be touched even if pid check returns false)
    let current_name = format!("session-{}", Uuid::new_v4());
    let current_session = runtime.join(&current_name);
    create_private_dir_atomic(&current_session, false).unwrap();
    write_json(
        &current_session.join(AGY_SESSION_METADATA_FILE),
        &AgySessionMetadata::new(tmp.path(), dead_pid),
    )
    .unwrap();

    // 5. Symlink session pointing outside agy-runtime
    let outside = tmp.path().join("outside-sentinel");
    fs::create_dir_all(&outside).unwrap();
    fs::write(outside.join("keep.txt"), b"keep").unwrap();
    let sym_session = runtime.join(format!("session-{}", Uuid::new_v4()));
    symlink(&outside, &sym_session).unwrap();

    // 6. Dead lease pointed to by shared.json
    let dead_group = Uuid::new_v4();
    let dead_lease = group_dir(&runtime, dead_group);
    create_private_dir_atomic(&dead_lease.join("pids"), true).unwrap();
    write_json(
        &dead_lease.join("pids").join(dead_pid.to_string()),
        &json!({ "pid": dead_pid }),
    )
    .unwrap();
    write_json(
        &runtime.join("shared.json"),
        &SharedGroup { group: dead_group },
    )
    .unwrap();

    // 7. Dead lease without pids directory
    let empty_dead_lease = group_dir(&runtime, Uuid::new_v4());
    create_private_dir_atomic(&empty_dead_lease, false).unwrap();

    // 8. Live lease
    let live_group = Uuid::new_v4();
    let live_lease = group_dir(&runtime, live_group);
    create_private_dir_atomic(&live_lease.join("pids"), true).unwrap();
    write_json(
        &live_lease.join("pids").join(live_pid.to_string()),
        &json!({ "pid": live_pid }),
    )
    .unwrap();

    // 9. Lease with symlinked pids dir (must fail closed and stay untouched)
    let sym_pids_lease = group_dir(&runtime, Uuid::new_v4());
    create_private_dir_atomic(&sym_pids_lease, false).unwrap();
    symlink(&outside, sym_pids_lease.join("pids")).unwrap();

    let sessions_dir = tmp.path().join("agy-rt");
    create_private_dir_atomic(&sessions_dir, true).unwrap();
    let dead_short = sessions_dir.join("s-dead0001");
    create_private_dir_atomic(&dead_short, false).unwrap();
    write_json(
        &dead_short.join(AGY_SESSION_METADATA_FILE),
        &AgySessionMetadata::new(tmp.path(), dead_pid),
    )
    .unwrap();
    let live_short = sessions_dir.join("s-11ee0002");
    create_private_dir_atomic(&live_short, false).unwrap();
    write_json(
        &live_short.join(AGY_SESSION_METADATA_FILE),
        &AgySessionMetadata::new(tmp.path(), live_pid),
    )
    .unwrap();

    sweep_orphaned_runtime_dirs(&runtime, Some(&sessions_dir), Some(&current_name), &|pid| {
        pid == live_pid
    });
    assert!(!dead_short.exists());
    assert!(live_short.exists());

    assert!(!dead_session_meta.exists());
    assert!(!dead_session_legacy.exists());
    assert!(live_session.exists());
    assert!(current_session.exists());
    assert!(fs::symlink_metadata(&sym_session).is_ok());
    assert!(outside.join("keep.txt").exists());
    assert!(!dead_lease.exists());
    assert!(!empty_dead_lease.exists());
    assert!(!runtime.join("shared.json").exists());
    assert!(live_lease.exists());
    assert!(sym_pids_lease.exists());
}

#[test]
fn sweeps_stale_metadata_less_orphan_past_grace_window_while_keeping_recent_ones() {
    let tmp = tempdir().unwrap();
    let runtime = tmp.path().join("agy-runtime");
    let sessions = tmp.path().join("agy-rt");
    create_private_dir_atomic(&runtime, true).unwrap();
    create_private_dir_atomic(&sessions, true).unwrap();

    let orphan_legacy = runtime.join(format!("session-{}", Uuid::new_v4()));
    let orphan_short = sessions.join("s-dead9999");
    let recent_short = sessions.join("s-new00001");
    create_private_dir_atomic(&orphan_legacy, false).unwrap();
    create_private_dir_atomic(&orphan_short, false).unwrap();
    create_private_dir_atomic(&recent_short, false).unwrap();

    let now = std::time::SystemTime::now();
    // With `now` only 30s in the future, none of the brand-new metadata-less dirs should be swept.
    let near_future = now + Duration::from_secs(30);
    sweep_orphaned_session_dir_at(
        &runtime,
        None,
        Some(current_uid()),
        &|_| false,
        near_future,
        ORPHAN_METADATA_LESS_GRACE_MS,
    );
    sweep_orphaned_session_dir_at(
        &sessions,
        None,
        Some(current_uid()),
        &|_| false,
        near_future,
        ORPHAN_METADATA_LESS_GRACE_MS,
    );
    assert!(orphan_legacy.exists());
    assert!(orphan_short.exists());
    assert!(recent_short.exists());

    // With `now` 11 minutes ahead, metadata-less orphans past the 10-minute grace window sweep cleanly
    // while current_session_name is still preserved!
    let far_future = now + Duration::from_secs(660);
    sweep_orphaned_session_dir_at(
        &runtime,
        None,
        Some(current_uid()),
        &|_| false,
        far_future,
        ORPHAN_METADATA_LESS_GRACE_MS,
    );
    sweep_orphaned_session_dir_at(
        &sessions,
        Some("s-new00001"),
        Some(current_uid()),
        &|_| false,
        far_future,
        ORPHAN_METADATA_LESS_GRACE_MS,
    );
    assert!(!orphan_legacy.exists());
    assert!(!orphan_short.exists());
    assert!(recent_short.exists());
}

#[test]
fn launch_policy_offline_fast_path_orphan_and_resume_flag_invariants() {
    let args = |items: &[&str]| items.iter().map(|s| s.to_string()).collect::<Vec<_>>();

    // Criterion 1: offline passthrough allowlist & guards
    for tok in OFFLINE_PASSTHROUGH_TOKENS {
        let argv = args(&[tok]);
        let res = classify_agy_offline_passthrough(&argv, false);
        assert!(res.offline_passthrough, "{tok} must passthrough offline");
        assert_eq!(res.matched_token, Some(tok));
        assert_eq!(res.reason, None);
    }
    assert!(classify_agy_offline_passthrough(&args(&["mcp", "list"]), false).offline_passthrough);
    assert!(
        classify_agy_offline_passthrough(&args(&["conversations", "list"]), false)
            .offline_passthrough
    );
    assert_eq!(
        classify_agy_offline_passthrough(&args(&["--help", "--model", "gemini-2.5-pro"]), false)
            .reason,
        Some("inference_flag_present")
    );
    assert_eq!(
        classify_agy_offline_passthrough(&args(&["-p", "hello"]), false).reason,
        Some("inference_flag_present")
    );
    assert_eq!(
        classify_agy_offline_passthrough(&args(&["--version"]), true).reason,
        Some("wrapper_session_flag")
    );
    assert_eq!(
        classify_agy_offline_passthrough(&args(&[]), false).reason,
        Some("empty_args")
    );
    assert_eq!(
        classify_agy_offline_passthrough(&args(&["usage"]), false).reason,
        Some("not_offline_command")
    );

    // Criterion 3: warm shared lease fast-path reuse vs Cloud probe fallback
    let warm_base = SharedLeaseFastPathInput {
        invalidated: false,
        account_id: Some("acc_a"),
        has_live_pids: true,
        remaining_ms: 1_800_000,
        min_remaining_ms: 60_000,
        heartbeat_age_ms: Some(12_000),
        warm_window_ms: 60_000,
        requested_pool: None,
        cached_pool: Some("gemini"),
        cached_gemini_depleted: Some(false),
        cached_claude_gpt_depleted: Some(false),
        cached_used_gemini_fallback: false,
        pinned_default_id: None,
    };
    assert_eq!(
        decide_shared_lease_fast_path(warm_base),
        SharedLeaseFastPathDecision {
            decision: SharedLeaseFastPath::FastReuse,
            reason: "warm_local_match",
        }
    );
    assert_eq!(
        decide_shared_lease_fast_path(SharedLeaseFastPathInput {
            heartbeat_age_ms: Some(75_000),
            ..warm_base
        })
        .reason,
        "heartbeat_stale"
    );
    assert_eq!(
        decide_shared_lease_fast_path(SharedLeaseFastPathInput {
            requested_pool: Some("claude_gpt"),
            ..warm_base
        })
        .reason,
        "pool_mismatch"
    );
    assert_eq!(
        decide_shared_lease_fast_path(SharedLeaseFastPathInput {
            pinned_default_id: Some("acc_b"),
            ..warm_base
        })
        .reason,
        "pinned_default_mismatch"
    );
    assert_eq!(
        decide_shared_lease_fast_path(SharedLeaseFastPathInput {
            account_id: Some(""),
            ..warm_base
        })
        .reason,
        "missing_account_id"
    );
    assert_eq!(
        decide_shared_lease_fast_path(SharedLeaseFastPathInput {
            invalidated: true,
            ..warm_base
        }),
        SharedLeaseFastPathDecision {
            decision: SharedLeaseFastPath::InvalidLocal,
            reason: "not_reusable_locally",
        }
    );

    // Criterion 4: orphan sweep decision grid
    assert_eq!(
        should_sweep_session_dir(true, false, true, 0, false, Some(600_000), 600_000),
        SessionSweepDecision {
            sweep: true,
            reason: "stale_metadata_less_orphan",
        }
    );
    assert_eq!(
        should_sweep_session_dir(true, false, true, 0, false, Some(30_000), 600_000),
        SessionSweepDecision {
            sweep: false,
            reason: "within_grace_window",
        }
    );
    assert_eq!(
        should_sweep_session_dir(true, false, false, 0, false, Some(9_999_999), 600_000),
        SessionSweepDecision {
            sweep: false,
            reason: "unsafe_dir",
        }
    );
    assert_eq!(
        should_sweep_session_dir(true, false, true, 1, false, Some(100), 600_000),
        SessionSweepDecision {
            sweep: true,
            reason: "dead_recorded_pids",
        }
    );

    // Criterion 5: -r / --resume / --conversation extraction
    assert_eq!(
        conversation_id(&args(&["-r", "conv-7", "hi"])),
        Some("conv-7")
    );
    assert_eq!(conversation_id(&args(&["-r=conv-7b"])), Some("conv-7b"));
    assert_eq!(conversation_id(&args(&["--resume=conv-8"])), Some("conv-8"));
    assert_eq!(
        conversation_id(&args(&["--resume", "conv-8b"])),
        Some("conv-8b")
    );
    assert_eq!(
        conversation_id(&args(&["--conversation", "conv-9"])),
        Some("conv-9")
    );
    assert_eq!(conversation_id(&args(&["--", "-r", "ignored"])), None);
    assert_eq!(conversation_id(&args(&["--", "--resume=ignored"])), None);
    assert_eq!(conversation_id(&args(&["-r"])), None);
    assert_eq!(conversation_id(&args(&["--resume="])), None);
}

#[test]
fn formal_property_grid_fast_path_and_orphan_sweep_never_violate_safety_invariants() {
    // Exhaustive small-domain grid verifying Rules to check from agy-launch-parity.md.
    for invalidated in [false, true] {
        for has_live_pids in [false, true] {
            for account_id in [None, Some(""), Some("acc_a")] {
                for hb_age in [None, Some(-1), Some(0), Some(60_000), Some(60_001)] {
                    for req_pool in [None, Some("gemini"), Some("claude_gpt")] {
                        for cached_pool in [None, Some("gemini"), Some("claude_gpt")] {
                            for gem_dep in [None, Some(false), Some(true)] {
                                for cg_dep in [None, Some(false), Some(true)] {
                                    let res =
                                        decide_shared_lease_fast_path(SharedLeaseFastPathInput {
                                            invalidated,
                                            account_id,
                                            has_live_pids,
                                            remaining_ms: 120_000,
                                            min_remaining_ms: 60_000,
                                            heartbeat_age_ms: hb_age,
                                            warm_window_ms: 60_000,
                                            requested_pool: req_pool,
                                            cached_pool,
                                            cached_gemini_depleted: gem_dep,
                                            cached_claude_gpt_depleted: cg_dep,
                                            cached_used_gemini_fallback: false,
                                            pinned_default_id: None,
                                        });
                                    if invalidated || !has_live_pids {
                                        assert_eq!(res.decision, SharedLeaseFastPath::InvalidLocal);
                                    }
                                    if res.decision == SharedLeaseFastPath::FastReuse {
                                        assert!(!invalidated && has_live_pids);
                                        assert!(account_id.is_some_and(|s| !s.is_empty()));
                                        assert!(hb_age.is_some_and(|a| (0..=60_000).contains(&a)));
                                        assert!(cached_pool.is_some());
                                        if req_pool == Some("claude_gpt") {
                                            assert_eq!(cached_pool, Some("claude_gpt"));
                                            assert_eq!(cg_dep, Some(false));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    for valid_name in [false, true] {
        for is_current in [false, true] {
            for is_safe in [false, true] {
                for pids in [0usize, 1] {
                    for any_alive in [false, true] {
                        for age in [None, Some(0u64), Some(599_999), Some(600_000)] {
                            let res = should_sweep_session_dir(
                                valid_name, is_current, is_safe, pids, any_alive, age, 600_000,
                            );
                            if !valid_name || is_current || !is_safe || (pids > 0 && any_alive) {
                                assert!(!res.sweep);
                            }
                            if pids == 0 && age.is_none_or(|a| a < 600_000) {
                                assert!(!res.sweep);
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn agy_heartbeat_refreshes_48h_plus_and_invalidates_shared_on_revoke() {
    let tmp = tempfile::tempdir().unwrap();
    let runtime = tmp.path().join("agy-runtime");
    let group = Uuid::new_v4();
    let dir = group_dir(&runtime, group);
    create_private_dir_atomic(&dir, true).unwrap();
    let lease_path = dir.join("lease.json");
    let shared_path = runtime.join("shared.json");

    let lease = Lease {
        id: "lse_agy_48h".into(),
        route: Url::parse("http://127.0.0.1:9999/v1/agy-gateway/lse_agy_48h").unwrap(),
        grant: "pddg_lse_agy_fixture".into(),
        email: "maya@example.test".into(),
        account_id: "acc_agy_1".into(),
        label: "maya-agy".into(),
        is_owner: Some(false),
        owner_login: Some("maya".into()),
        invalidated: false,
        auto_rotate: Some(true),
        expires_at: "2026-12-16T00:00:00Z".into(),
        last_heartbeat_at: "2026-12-15T00:00:00Z".into(),
        cached_pool_state: None,
    };
    write_json(&lease_path, &lease).unwrap();
    write_json(&shared_path, &SharedGroup { group }).unwrap();

    for next_exp in [
        "2026-12-17T00:00:00Z",
        "2026-12-18T00:00:00Z",
        "2026-12-19T00:00:00Z",
    ] {
        apply_agy_heartbeat_refresh(
            &lease_path,
            "lse_agy_48h",
            &json!({ "expires_at": next_exp }),
        );
        let updated: Lease = read_json(&lease_path).unwrap();
        assert_eq!(updated.expires_at, next_exp);
        assert!(!updated.invalidated);
        assert!(shared_path.exists());
    }

    assert!(apply_agy_heartbeat_invalidation(
        &runtime,
        group,
        &lease_path,
        "lse_agy_48h"
    ));
    assert!(!shared_path.exists());
    let invalidated: Lease = read_json(&lease_path).unwrap();
    assert!(invalidated.invalidated);
}
