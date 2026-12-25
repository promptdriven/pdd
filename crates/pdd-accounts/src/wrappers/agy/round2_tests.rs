// Prompt: prompts/cli/pdd-agy.prompt.md

use super::*;

#[test]
fn changed_workspace_conversation_detects_raw_fallback_update_when_canonical_unchanged() {
    let keys = vec!["/private/var/work".to_string(), "/var/work".to_string()];
    let prev = BTreeMap::from([
        ("/private/var/work".to_string(), "old-canon".to_string()),
        ("/var/work".to_string(), "old-raw".to_string()),
    ]);
    let latest = BTreeMap::from([
        ("/private/var/work".to_string(), "old-canon".to_string()),
        ("/var/work".to_string(), "new-raw-42".to_string()),
    ]);
    assert_eq!(
        changed_workspace_conversation(&prev, &latest, &keys),
        Some("new-raw-42")
    );
    // When both unchanged -> None
    assert_eq!(changed_workspace_conversation(&prev, &prev, &keys), None);
}

#[test]
fn lease_invalidator_ignores_late_invalidation_for_already_rotated_lease() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("agy-runtime");
    let session = tmp.path().join("s-1");
    fs::create_dir_all(&root).unwrap();
    fs::create_dir_all(&session).unwrap();
    let group_b = Uuid::new_v4();
    let dir_b = group_dir(&root, group_b);
    fs::create_dir_all(&dir_b).unwrap();
    let lease_b = json!({
        "lease_id": "lse_new_b",
        "route": "http://127.0.0.1:9/v1/agy-gateway/lse_new_b",
        "grant": "grant_b",
        "email": "b@example.test",
        "invalidated": false,
        "expires_at": "2099-01-01T00:00:00Z",
        "last_heartbeat_at": "2099-01-01T00:00:00Z"
    });
    write_json(&dir_b.join("lease.json"), &lease_b).unwrap();
    write_json(
        &session.join("membership.json"),
        &Membership {
            group: group_b,
            lease_id: "lse_new_b".to_string(),
            pid: std::process::id(),
        },
    )
    .unwrap();

    let inv = lease_invalidator(root.clone(), session.clone(), group_b);
    // Late invalidation for old lease A must NOT invalidate new lease B!
    inv("lse_old_a");
    let after_old: Value =
        serde_json::from_str(&fs::read_to_string(dir_b.join("lease.json")).unwrap()).unwrap();
    assert_eq!(after_old["invalidated"], false);

    // Matching invalidation for lease B MUST invalidate lease B.
    inv("lse_new_b");
    let after_new: Value =
        serde_json::from_str(&fs::read_to_string(dir_b.join("lease.json")).unwrap()).unwrap();
    assert_eq!(after_new["invalidated"], true);

    // If session cleanup already deleted membership.json, a late invalidator call with a
    // non-empty failed_lease_id MUST NOT fall back to initial_group and invalidate it.
    let dir_init = group_dir(&root, group_b);
    fs::create_dir_all(&dir_init).unwrap();
    write_json(
        &dir_init.join("lease.json"),
        &json!({
            "lease_id": "lse_live_other",
            "route": "http://127.0.0.1:9/v1/agy-gateway/lse_live_other",
            "grant": "grant_other",
            "email": "o@example.test",
            "invalidated": false,
            "expires_at": "2099-01-01T00:00:00Z",
            "last_heartbeat_at": "2099-01-01T00:00:00Z"
        }),
    )
    .unwrap();
    write_json(&root.join("shared.json"), &SharedGroup { group: group_b }).unwrap();
    let _ = fs::remove_file(session.join("membership.json"));
    inv("lse_old_a");
    let after_missing: Value =
        serde_json::from_str(&fs::read_to_string(dir_init.join("lease.json")).unwrap()).unwrap();
    assert_eq!(
            after_missing["invalidated"], false,
            "missing membership.json must not fall back to initial_group and invalidate another live lease"
        );
}
#[test]
fn lease_reacquirer_checks_failed_lease_id_and_reconciles_replacement_without_invalidating_it() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("agy-rt");
    let session = tmp.path().join("s-1");
    fs::create_dir_all(&root).unwrap();
    fs::create_dir_all(&session).unwrap();
    let group_b = Uuid::new_v4();
    let dir_b = group_dir(&root, group_b);
    fs::create_dir_all(&dir_b).unwrap();
    let lease_b = json!({
        "lease_id": "lse_replacement_b",
        "route": "http://127.0.0.1:9/v1/agy-gateway/lse_replacement_b",
        "grant": "grant_replacement_b",
        "email": "b@example.test",
        "account_id": "acc_replacement_b",
        "invalidated": false,
        "expires_at": "2099-01-01T00:00:00Z",
        "last_heartbeat_at": "2099-01-01T00:00:00Z",
        "cached_pool_state": {
            "pool": "gemini",
            "gemini_depleted": false,
            "claude_gpt_depleted": false,
            "used_gemini_fallback": false
        }
    });
    write_json(&dir_b.join("lease.json"), &lease_b).unwrap();
    write_json(&root.join("shared.json"), &SharedGroup { group: group_b }).unwrap();
    write_json(
        &session.join("membership.json"),
        &Membership {
            group: group_b,
            lease_id: "lse_replacement_b".to_string(),
            pid: std::process::id(),
        },
    )
    .unwrap();

    let active_beat: ActiveHeartbeatSlot = Arc::new(std::sync::Mutex::new(None));
    let dedupe = Arc::new(DedupeCache::new());
    let reacq = lease_reacquirer(
        root.clone(),
        session.clone(),
        Some(AgyModelGroup::Gemini),
        Some("gemini".to_string()),
        None,
        false,
        tmp.path().to_path_buf(),
        BTreeMap::new(),
        active_beat,
        dedupe,
        false,
    );

    // Calling reacquire with STALE lease A when membership.json already holds lease B
    // MUST NOT invalidate lease B or clear shared.json — it must reconcile and return B!
    let reconciled = reacq("lse_stale_a").expect("should reconcile to replacement lease B");
    assert_eq!(reconciled.lease_id, "lse_replacement_b");
    assert_eq!(reconciled.grant, "grant_replacement_b");
    let after_b: Value =
        serde_json::from_str(&fs::read_to_string(dir_b.join("lease.json")).unwrap()).unwrap();
    assert_eq!(
        after_b["invalidated"], false,
        "replacement lease B must NOT be invalidated by stale lease A reacquire"
    );
    assert!(
        root.join("shared.json").exists(),
        "shared.json pointing to replacement lease B must stay intact"
    );

    // When direct-upstream override requires loopback routes, a non-loopback replacement
    // route MUST be rejected rather than silently adopted during mid-session rotation.
    let lease_remote = json!({
        "lease_id": "lse_replacement_b",
        "route": "https://gw.example.test/v1/agy-gateway/lse_replacement_b",
        "grant": "grant_replacement_b",
        "email": "b@example.test",
        "invalidated": false,
        "expires_at": "2099-01-01T00:00:00Z",
        "last_heartbeat_at": "2099-01-01T00:00:00Z"
    });
    write_json(&dir_b.join("lease.json"), &lease_remote).unwrap();
    let reacq_loopback = lease_reacquirer(
        root.clone(),
        session.clone(),
        Some(AgyModelGroup::Gemini),
        Some("gemini".to_string()),
        None,
        true,
        tmp.path().to_path_buf(),
        BTreeMap::new(),
        Arc::new(std::sync::Mutex::new(None)),
        Arc::new(DedupeCache::new()),
        false,
    );
    assert!(
        reacq_loopback("lse_stale_a").is_none(),
        "require_loopback_route=true must refuse non-loopback replacement routes"
    );
}

#[test]
fn claude_window_reacquisition_excludes_failed_seat_before_selection_and_recovers_while_gemini_window_holds_shared_seat(
) {
    use std::io::{Read, Write};
    use std::net::TcpListener;

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let seen_skips = Arc::new(std::sync::Mutex::new(Vec::<Vec<String>>::new()));
    let seen_skips_c = Arc::clone(&seen_skips);
    let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let stop_c = Arc::clone(&stop);
    listener.set_nonblocking(true).unwrap();

    let srv = std::thread::spawn(move || {
        while !stop_c.load(std::sync::atomic::Ordering::SeqCst) {
            match listener.accept() {
                Ok((mut stream, _)) => {
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
                    let mut buf = vec![0u8; 8192];
                    let n = stream.read(&mut buf).unwrap_or(0);
                    let req = String::from_utf8_lossy(&buf[..n]).into_owned();
                    let first = req.lines().next().unwrap_or("");
                    let body_text = req.split("\r\n\r\n").nth(1).unwrap_or("");
                    let (status, resp_body) = if first.starts_with("GET /v1/accounts") {
                        (
                                "200 OK",
                                json!({
                                    "accounts": [
                                        {
                                            "account_id": "acc_seat_a",
                                            "label": "seat-a",
                                            "provider": "agy",
                                            "state": "ready",
                                            "is_owner": true,
                                            "agy_quota_groups": [
                                                {"name": "gemini", "buckets": [{"window": "5h", "remaining_percent": 90}]},
                                                {"name": "claude_gpt", "buckets": [{"window": "5h", "remaining_percent": 85}]}
                                            ]
                                        },
                                        {
                                            "account_id": "acc_seat_b",
                                            "label": "seat-b",
                                            "provider": "agy",
                                            "state": "ready",
                                            "is_owner": true,
                                            "agy_quota_groups": [
                                                {"name": "gemini", "buckets": [{"window": "5h", "remaining_percent": 0}]},
                                                {"name": "claude_gpt", "buckets": [{"window": "5h", "remaining_percent": 80}]}
                                            ]
                                        }
                                    ]
                                })
                                .to_string(),
                            )
                    } else if first.contains("/heartbeat") {
                        (
                            "200 OK",
                            json!({"ok": true, "expires_at": "2099-01-01T00:00:00Z"}).to_string(),
                        )
                    } else if first.starts_with("POST /v1/accounts/lease") {
                        let parsed: Value =
                            serde_json::from_str(body_text).unwrap_or_else(|_| json!({}));
                        let skips: Vec<String> = parsed["skip_account_ids"]
                            .as_array()
                            .map(|arr| {
                                arr.iter()
                                    .filter_map(Value::as_str)
                                    .map(str::to_string)
                                    .collect()
                            })
                            .unwrap_or_default();
                        seen_skips_c.lock().unwrap().push(skips.clone());
                        if skips.iter().any(|s| s == "acc_seat_a")
                            && skips.iter().any(|s| s == "acc_seat_b")
                        {
                            ("200 OK", json!({"state": "no_ready_account"}).to_string())
                        } else {
                            (
                                    "200 OK",
                                    json!({
                                        "state": "leased",
                                        "account": {
                                            "account_id": "acc_seat_a",
                                            "label": "seat-a",
                                            "email": "a@example.test",
                                            "agy_quota_groups": [
                                                {"name": "gemini", "buckets": [{"window": "5h", "remaining_percent": 90}]},
                                                {"name": "claude_gpt", "buckets": [{"window": "5h", "remaining_percent": 85}]}
                                            ]
                                        },
                                        "lease": {
                                            "lease_id": "lse_rotated_a",
                                            "delivery_mode": "gateway_grant",
                                            "agy_gateway_url": format!("http://{addr}/v1/agy-gateway/lse_rotated_a"),
                                            "gateway_bearer_token": "pddg_rotated_seat_a",
                                            "expires_at": "2099-01-01T00:00:00Z"
                                        }
                                    })
                                    .to_string(),
                                )
                        }
                    } else {
                        ("200 OK", json!({"ok": true}).to_string())
                    };
                    let resp = format!(
                            "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                            resp_body.len()
                        );
                    let _ = stream.write_all(resp.as_bytes());
                    let _ = stream.flush();
                }
                Err(ref e) if e.kind() == io::ErrorKind::WouldBlock => {
                    std::thread::sleep(Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
    });

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("agy-rt");
    let session_w2 = tmp.path().join("s-w2");
    fs::create_dir_all(&root).unwrap();
    fs::create_dir_all(&session_w2).unwrap();

    // Window 1 holds live shared seat A (healthy Gemini + Claude).
    let group_a = Uuid::new_v4();
    let dir_a = group_dir(&root, group_a);
    fs::create_dir_all(dir_a.join("pids")).unwrap();
    write_json(
        &dir_a.join("lease.json"),
        &json!({
            "lease_id": "lse_win1_a",
            "account_id": "acc_seat_a",
            "label": "seat-a",
            "route": format!("http://{addr}/v1/agy-gateway/lse_win1_a"),
            "grant": "pddg_win1_a",
            "email": "a@example.test",
            "invalidated": false,
            "expires_at": "2099-01-01T00:00:00Z",
            "last_heartbeat_at": "2000-01-01T00:00:00Z"
        }),
    )
    .unwrap();
    write_json(
        &dir_a.join("pids").join(std::process::id().to_string()),
        &json!({"pid": std::process::id()}),
    )
    .unwrap();
    write_json(&root.join("shared.json"), &SharedGroup { group: group_a }).unwrap();

    // Window 2 (`--model claude-*`) holds seat B (0% Gemini, healthy Claude), which just failed.
    let group_b = Uuid::new_v4();
    let dir_b = group_dir(&root, group_b);
    fs::create_dir_all(dir_b.join("pids")).unwrap();
    write_json(
        &dir_b.join("lease.json"),
        &json!({
            "lease_id": "lse_win2_b",
            "account_id": "acc_seat_b",
            "label": "seat-b",
            "route": format!("http://{addr}/v1/agy-gateway/lse_win2_b"),
            "grant": "pddg_win2_b",
            "email": "b@example.test",
            "invalidated": false,
            "expires_at": "2099-01-01T00:00:00Z",
            "last_heartbeat_at": "2099-01-01T00:00:00Z"
        }),
    )
    .unwrap();
    write_json(
        &session_w2.join("membership.json"),
        &Membership {
            group: group_b,
            lease_id: "lse_win2_b".to_string(),
            pid: std::process::id(),
        },
    )
    .unwrap();

    let mut env = BTreeMap::new();
    env.insert("PDD_ACCOUNTS_URL".to_string(), format!("http://{addr}"));
    env.insert("PDD_TOKEN".to_string(), "tok_test_rotate".to_string());
    env.insert(
        "HOME".to_string(),
        tmp.path().to_string_lossy().into_owned(),
    );

    let reacq = lease_reacquirer(
        root.clone(),
        session_w2.clone(),
        Some(AgyModelGroup::ClaudeGpt),
        Some("claude_gpt".to_string()),
        None,
        true,
        tmp.path().to_path_buf(),
        env,
        Arc::new(std::sync::Mutex::new(None)),
        Arc::new(DedupeCache::new()),
        false,
    );
    let rotated = reacq("lse_win2_b")
            .expect("Window 2 rotating off failed seat B must recover onto seat A instead of skipping all seats");
    assert_eq!(rotated.lease_id, "lse_rotated_a");
    {
        let skips = seen_skips.lock().unwrap();
        assert!(!skips.is_empty());
        assert!(
            skips.iter().any(|s| s == &vec!["acc_seat_b".to_string()]),
            "reacquire must skip only failed seat B, never both seats: {skips:?}"
        );
    }
    let shared_after: SharedGroup = read_json(&root.join("shared.json")).unwrap();
    assert_eq!(
        shared_after.group, group_a,
        "Window 1's shared.json pointer to seat A must be preserved"
    );

    // Same-account shared.json lease must NOT be rejoined when rotating off that account,
    // AND single-window rotation (with shared.json cleared) must still fetch `/v1/accounts`
    // so quota-aware selection picks healthy seat A over depleted-Gemini seat B.
    let group_b2 = Uuid::new_v4();
    let dir_b2 = group_dir(&root, group_b2);
    fs::create_dir_all(dir_b2.join("pids")).unwrap();
    write_json(
        &dir_b2.join("lease.json"),
        &json!({
            "lease_id": "lse_other_win_b2",
            "account_id": "acc_seat_b",
            "label": "seat-b",
            "route": format!("http://{addr}/v1/agy-gateway/lse_other_win_b2"),
            "grant": "pddg_win_b2",
            "email": "b@example.test",
            "invalidated": false,
            "expires_at": "2099-01-01T00:00:00Z",
            "last_heartbeat_at": "2099-01-01T00:00:00Z"
        }),
    )
    .unwrap();
    write_json(
        &dir_b2.join("pids").join(std::process::id().to_string()),
        &json!({"pid": std::process::id()}),
    )
    .unwrap();
    write_json(&root.join("shared.json"), &SharedGroup { group: group_b2 }).unwrap();

    let group_b3 = Uuid::new_v4();
    let dir_b3 = group_dir(&root, group_b3);
    fs::create_dir_all(dir_b3.join("pids")).unwrap();
    write_json(
        &dir_b3.join("lease.json"),
        &json!({
            "lease_id": "lse_failed_b3",
            "account_id": "acc_seat_b",
            "label": "seat-b",
            "route": format!("http://{addr}/v1/agy-gateway/lse_failed_b3"),
            "grant": "pddg_b3",
            "email": "b@example.test",
            "invalidated": false,
            "expires_at": "2099-01-01T00:00:00Z",
            "last_heartbeat_at": "2099-01-01T00:00:00Z"
        }),
    )
    .unwrap();
    let session_w3 = tmp.path().join("s-w3");
    fs::create_dir_all(&session_w3).unwrap();
    write_json(
        &session_w3.join("membership.json"),
        &Membership {
            group: group_b3,
            lease_id: "lse_failed_b3".to_string(),
            pid: std::process::id(),
        },
    )
    .unwrap();
    let mut env_w3 = BTreeMap::new();
    env_w3.insert("PDD_ACCOUNTS_URL".to_string(), format!("http://{addr}"));
    env_w3.insert("PDD_TOKEN".to_string(), "tok_test_rotate".to_string());
    env_w3.insert(
        "HOME".to_string(),
        tmp.path().to_string_lossy().into_owned(),
    );
    let reacq_w3 = lease_reacquirer(
        root.clone(),
        session_w3,
        Some(AgyModelGroup::ClaudeGpt),
        Some("claude_gpt".to_string()),
        None,
        true,
        tmp.path().to_path_buf(),
        env_w3,
        Arc::new(std::sync::Mutex::new(None)),
        Arc::new(DedupeCache::new()),
        false,
    );
    let rotated_w3 = reacq_w3("lse_failed_b3").expect(
        "must rotate off failed acc_seat_b rather than rejoining another acc_seat_b shared lease",
    );
    assert_eq!(
        rotated_w3.lease_id, "lse_rotated_a",
        "must NOT rejoin same-account shared lease lse_other_win_b2"
    );
    let shared_preserved: SharedGroup = read_json(&root.join("shared.json")).unwrap();
    assert_eq!(
        shared_preserved.group, group_b2,
        "rejected same-account shared.json held by another window must be preserved"
    );

    stop.store(true, std::sync::atomic::Ordering::SeqCst);
    let _ = srv.join();
}

#[cfg(unix)]
#[test]
fn workspace_resume_keys_includes_validated_pwd_and_reconciles_aliases_on_merge() {
    let tmp = tempfile::tempdir().unwrap();
    let personal = tmp.path().join("personal");
    let isolated = tmp.path().join("isolated");
    let real_ws = tmp.path().join("real-ws");
    let link_ws = tmp.path().join("link-ws");
    fs::create_dir_all(&personal).unwrap();
    fs::create_dir_all(&real_ws).unwrap();
    std::os::unix::fs::symlink(&real_ws, &link_ws).unwrap();

    let canon_str = fs::canonicalize(&real_ws)
        .unwrap()
        .to_string_lossy()
        .into_owned();
    let link_str = link_ws.to_string_lossy().into_owned();

    // Seed personal index with BOTH canonical (old-canon) and symlink (old-link) entries.
    let personal_idx_path = personal.join(".gemini/antigravity-cli/cache/last_conversations.json");
    fs::create_dir_all(personal_idx_path.parent().unwrap()).unwrap();
    fs::write(
        &personal_idx_path,
        serde_json::to_vec(&json!({
            &canon_str: "old-canon",
            &link_str: "old-link",
        }))
        .unwrap(),
    )
    .unwrap();

    let profile = Profile::stage(&personal, &isolated).unwrap();
    let mut env = BTreeMap::new();
    env.insert("PWD".to_string(), link_str.clone());
    let keys = workspace_resume_keys(&real_ws, &env);
    assert!(keys.contains(&canon_str));
    assert!(keys.contains(&link_str));

    // Simulate agy updating ONLY the symlink key to new-raw-42 while canonical stays old-canon.
    let previous = profile.resume_index().unwrap().unwrap();
    let mut latest = previous.clone();
    latest.insert(link_str.clone(), "new-raw-42".to_string());
    assert_eq!(
        changed_workspace_conversation(&previous, &latest, &keys),
        Some("new-raw-42")
    );
    let mut expected_personal: BTreeMap<String, Option<String>> = keys
        .iter()
        .map(|k| (k.clone(), previous.get(k).cloned()))
        .collect();
    profile
        .merge_resume_index_with_aliases(&previous, &latest, &keys, &mut expected_personal)
        .unwrap();

    let merged: BTreeMap<String, String> =
        serde_json::from_slice(&fs::read(&personal_idx_path).unwrap()).unwrap();
    assert_eq!(
        merged.get(&link_str).map(String::as_str),
        Some("new-raw-42")
    );
    assert_eq!(
        merged.get(&canon_str).map(String::as_str),
        Some("new-raw-42")
    );
    assert_eq!(
        lookup_workspace_conversation(&merged, &keys),
        Some("new-raw-42")
    );

    let previous2 = latest;
    let mut latest2 = previous2.clone();
    latest2.insert(link_str.clone(), "new-raw-99".to_string());
    profile
        .merge_resume_index_with_aliases(&previous2, &latest2, &keys, &mut expected_personal)
        .unwrap();
    let merged2: BTreeMap<String, String> =
        serde_json::from_slice(&fs::read(&personal_idx_path).unwrap()).unwrap();
    assert_eq!(
        merged2.get(&link_str).map(String::as_str),
        Some("new-raw-99")
    );
    assert_eq!(
        merged2.get(&canon_str).map(String::as_str),
        Some("new-raw-99")
    );

    let mut ext = merged2.clone();
    ext.insert(canon_str.clone(), "external-X".to_string());
    fs::write(&personal_idx_path, serde_json::to_vec(&ext).unwrap()).unwrap();
    let previous3 = latest2;
    let mut latest3 = previous3.clone();
    latest3.insert(link_str.clone(), "new-raw-100".to_string());
    profile
        .merge_resume_index_with_aliases(&previous3, &latest3, &keys, &mut expected_personal)
        .unwrap();
    let merged3: BTreeMap<String, String> =
        serde_json::from_slice(&fs::read(&personal_idx_path).unwrap()).unwrap();
    assert_eq!(
        merged3.get(&canon_str).map(String::as_str),
        Some("external-X"),
        "concurrent external edit on personal canonical entry must be preserved"
    );
    assert_eq!(
        merged3.get(&link_str).map(String::as_str),
        Some("new-raw-100")
    );
}

#[test]
fn lease_reacquirer_reconciles_inplace_replaced_lease_without_invalidating_it() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("agy-root");
    let group = Uuid::new_v4();
    let session = root.join("sessions").join(Uuid::new_v4().to_string());
    fs::create_dir_all(group_dir(&root, group)).unwrap();
    fs::create_dir_all(&session).unwrap();

    // membership.json still points to the old failed lease_id, while groups/<group>/lease.json
    // has already been replaced in-place by a fresh reusable lease.
    write_json(
        &session.join("membership.json"),
        &Membership {
            group,
            lease_id: "lse_stale_old".into(),
            pid: std::process::id(),
        },
    )
    .unwrap();
    write_json(&root.join("shared.json"), &SharedGroup { group }).unwrap();
    let fresh_route = Url::parse("http://[::1]:45123/v1/agy-gateway/lse_inplace_fresh").unwrap();
    let now_ms = now_epoch_ms();
    write_json(
        &group_dir(&root, group).join("lease.json"),
        &Lease {
            id: "lse_inplace_fresh".into(),
            route: fresh_route.clone(),
            grant: "pddg_inplace_fresh".into(),
            email: "fresh@example.com".into(),
            account_id: "acc_fresh".into(),
            label: "fresh".into(),
            is_owner: Some(true),
            owner_login: Some("fresh".into()),
            invalidated: false,
            auto_rotate: Some(true),
            expires_at: iso_from_epoch_ms(now_ms + 600_000),
            last_heartbeat_at: iso_from_epoch_ms(now_ms),
            cached_pool_state: None,
        },
    )
    .unwrap();

    let reacq = lease_reacquirer(
        root.clone(),
        session.clone(),
        None,
        None,
        None,
        true, // require_loopback_route also validates IPv6 [::1] via shared typed is_loopback_url!
        dir.path().to_path_buf(),
        BTreeMap::new(),
        Arc::new(std::sync::Mutex::new(None)),
        Arc::new(DedupeCache::new()),
        false,
    );
    let route = reacq("lse_stale_old")
        .expect("reacquirer must reconcile to the in-place replacement lease");
    assert_eq!(route.lease_id, "lse_inplace_fresh");
    assert_eq!(route.route, fresh_route);
    assert_eq!(route.grant, "pddg_inplace_fresh");

    let persisted_lease = read_json::<Lease>(&group_dir(&root, group).join("lease.json")).unwrap();
    assert!(
        !persisted_lease.invalidated,
        "in-place replacement lease must NOT be invalidated"
    );
    assert!(
        read_json::<SharedGroup>(&root.join("shared.json")).is_some(),
        "shared.json pointing to in-place replacement group must be preserved"
    );
    let persisted_member = read_json::<Membership>(&session.join("membership.json")).unwrap();
    assert_eq!(persisted_member.lease_id, "lse_inplace_fresh");
}
