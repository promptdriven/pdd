// Prompt: prompts/cli/codex-rollout-repair.prompt.md

use super::*;
use tempfile::tempdir;

fn create_threads_db(db_path: &Path, rows: &[(&str, &str, &str)]) {
    let conn = Connection::open(db_path).unwrap();
    conn.execute_batch(
        "CREATE TABLE threads (
                id TEXT PRIMARY KEY,
                rollout_path TEXT NOT NULL,
                title TEXT NOT NULL
            );",
    )
    .unwrap();
    for (id, rollout_path, title) in rows {
        conn.execute(
            "INSERT INTO threads (id, rollout_path, title) VALUES (?1, ?2, ?3)",
            params![id, rollout_path, title],
        )
        .unwrap();
    }
}

fn read_threads_rows(db_path: &Path) -> Vec<(String, String, String)> {
    let conn = Connection::open(db_path).unwrap();
    let mut stmt = conn
        .prepare("SELECT id, rollout_path, title FROM threads ORDER BY id")
        .unwrap();
    stmt.query_map([], |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)))
        .unwrap()
        .map(Result::unwrap)
        .collect()
}

#[test]
fn canonicalize_matches_story_cases() {
    let user_home = Path::new("home/.codex");
    let rt_root = Path::new("state/codex-runtime");
    let active = vec![PathBuf::from("state/codex-runtime/pane-ab12c")];
    let mut existing = HashSet::new();
    existing.insert("home/.codex/sessions/2026/12/19/rollout-1.jsonl".to_string());
    existing.insert("home/.codex/sessions/2026/12/18/rollout-a.jsonl".to_string());
    existing.insert("home/.codex/archived_sessions/2026/12/17/rollout-b.jsonl".to_string());

    // 1. Herdr pane rollout -> rewritten
    let r1 = canonicalize_rollout_path_with_checker(
        "state/codex-runtime/pane-ab12c/sessions/2026/12/19/rollout-1.jsonl",
        user_home,
        Some(rt_root),
        &active,
        |p, _, _| existing.contains(&normalize_slashes(&p.to_string_lossy())),
    );
    assert!(r1.rewritten);
    assert_eq!(r1.reason, CanonicalizeReason::Rewritten);
    assert_eq!(
        r1.target_path.as_deref().map(normalize_slashes).as_deref(),
        Some("home/.codex/sessions/2026/12/19/rollout-1.jsonl")
    );

    // 2. Batch auto-heal: dead pane + pin archived + already durable
    let batch = plan_codex_rollout_repairs(
            user_home,
            Some(rt_root),
            &[],
            &[
                RolloutRow {
                    id: "thr-pane".into(),
                    rollout_path:
                        "old-state/codex-runtime/pane-dead9/sessions/2026/12/18/rollout-a.jsonl"
                            .into(),
                },
                RolloutRow {
                    id: "thr-pin".into(),
                    rollout_path:
                        "state/codex-runtime/pdd-codex-pin-77/archived_sessions/2026/12/17/rollout-b.jsonl"
                            .into(),
                },
                RolloutRow {
                    id: "thr-ok".into(),
                    rollout_path: "home/.codex/sessions/2026/12/19/rollout-1.jsonl".into(),
                },
            ],
            &existing,
        );
    assert_eq!(batch.scanned, 3);
    assert_eq!(batch.repaired, 2);
    assert_eq!(batch.skipped, 1);
    assert_eq!(batch.updates[0].id, "thr-pane");
    assert_eq!(
        normalize_slashes(&batch.updates[0].new_path),
        "home/.codex/sessions/2026/12/18/rollout-a.jsonl"
    );
    assert_eq!(batch.updates[1].id, "thr-pin");
    assert_eq!(
        normalize_slashes(&batch.updates[1].new_path),
        "home/.codex/archived_sessions/2026/12/17/rollout-b.jsonl"
    );

    // 3. Missing durable file -> missing_target
    let r3 = canonicalize_rollout_path_with_checker(
        "state/codex-runtime/pane-ab12c/sessions/2026/12/19/missing.jsonl",
        user_home,
        Some(rt_root),
        &active,
        |p, _, _| existing.contains(&normalize_slashes(&p.to_string_lossy())),
    );
    assert!(!r3.rewritten);
    assert_eq!(r3.reason, CanonicalizeReason::MissingTarget);

    // 4. Traversal -> unsafe_path
    let r4 = canonicalize_rollout_path_with_checker(
        "state/codex-runtime/pane-ab12c/sessions/../../etc/passwd",
        user_home,
        Some(rt_root),
        &active,
        |_, _, _| true,
    );
    assert!(!r4.rewritten);
    assert_eq!(r4.reason, CanonicalizeReason::UnsafePath);

    // 5. Unrelated path -> not_runtime_path
    let r5 = canonicalize_rollout_path_with_checker(
        "custom/other/sessions/rollout-9.jsonl",
        user_home,
        Some(rt_root),
        &active,
        |_, _, _| true,
    );
    assert!(!r5.rewritten);
    assert_eq!(r5.reason, CanonicalizeReason::NotRuntimePath);

    // 6. Control chars -> unsafe_path
    let r6 = canonicalize_rollout_path_with_checker(
        "state/codex-runtime/pane-ab12c/sessions/rollout\0.jsonl",
        user_home,
        Some(rt_root),
        &active,
        |_, _, _| true,
    );
    assert!(!r6.rewritten);
    assert_eq!(r6.reason, CanonicalizeReason::UnsafePath);
}

#[test]
fn sqlite_repair_heals_dead_panes_preserves_titles_and_is_idempotent() {
    let tmp = tempdir().unwrap();
    let user_home = tmp.path().join(".codex");
    let rt_root = tmp.path().join("state").join("codex-runtime");
    fs::create_dir_all(
        user_home
            .join("sessions")
            .join("2026")
            .join("12")
            .join("19"),
    )
    .unwrap();
    fs::create_dir_all(
        user_home
            .join("archived_sessions")
            .join("2026")
            .join("12")
            .join("17"),
    )
    .unwrap();

    let durable_active = user_home
        .join("sessions")
        .join("2026")
        .join("12")
        .join("19")
        .join("rollout-1.jsonl");
    let durable_archived = user_home
        .join("archived_sessions")
        .join("2026")
        .join("12")
        .join("17")
        .join("rollout-2.jsonl");
    fs::write(&durable_active, "{\"msg\":\"hello\"}\n").unwrap();
    fs::write(&durable_archived, "{\"msg\":\"archived\"}\n").unwrap();

    let db_path = user_home.join("state_5.sqlite");
    let dead_pane = rt_root
        .join("pane-dead99")
        .join("sessions/2026/12/19/rollout-1.jsonl");
    let dead_pin = rt_root
        .join("pdd-codex-pin-77")
        .join("archived_sessions/2026/12/17/rollout-2.jsonl");
    let missing = rt_root
        .join("pane-gone")
        .join("sessions/2026/12/19/does-not-exist.jsonl");
    let unrelated = tmp.path().join("other/sessions/rollout-9.jsonl");

    create_threads_db(
        &db_path,
        &[
            ("t1", &dead_pane.to_string_lossy(), "Herdr Pane Chat"),
            ("t2", &dead_pin.to_string_lossy(), "Pinned Archived Chat"),
            ("t3", &missing.to_string_lossy(), "Missing Target Chat"),
            ("t4", &unrelated.to_string_lossy(), "Unrelated Chat"),
        ],
    );

    let report = repair_codex_sqlite_rollout_paths(&user_home, None, Some(&rt_root), &[]);
    assert_eq!(report.scanned, 4);
    assert_eq!(report.repaired, 2);
    assert_eq!(report.skipped, 2);

    let rows = read_threads_rows(&db_path);
    assert_eq!(
        rows,
        vec![
            (
                "t1".to_string(),
                durable_active.to_string_lossy().into_owned(),
                "Herdr Pane Chat".to_string()
            ),
            (
                "t2".to_string(),
                durable_archived.to_string_lossy().into_owned(),
                "Pinned Archived Chat".to_string()
            ),
            (
                "t3".to_string(),
                missing.to_string_lossy().into_owned(),
                "Missing Target Chat".to_string()
            ),
            (
                "t4".to_string(),
                unrelated.to_string_lossy().into_owned(),
                "Unrelated Chat".to_string()
            ),
        ]
    );

    // Second run is a clean idempotent no-op.
    let report2 = repair_codex_sqlite_rollout_paths(&user_home, None, Some(&rt_root), &[]);
    assert_eq!(report2.scanned, 4);
    assert_eq!(report2.repaired, 0);
    assert_eq!(report2.skipped, 4);
}

#[cfg(unix)]
#[test]
fn sqlite_repair_refuses_symlinked_db_and_symlinked_rollout_target() {
    use std::os::unix::fs::symlink;

    let tmp = tempdir().unwrap();
    let user_home = tmp.path().join(".codex");
    let rt_root = tmp.path().join("state").join("codex-runtime");
    fs::create_dir_all(user_home.join("sessions/2026/12/19")).unwrap();

    let outside = tmp.path().join("outside-secret.jsonl");
    fs::write(&outside, "secret").unwrap();
    let symlink_rollout = user_home.join("sessions/2026/12/19/evil.jsonl");
    symlink(&outside, &symlink_rollout).unwrap();

    // Real DB with row pointing at symlinked target -> must NOT rewrite
    let real_db = user_home.join("state_5.sqlite");
    let evil_pane = rt_root
        .join("pane-abc")
        .join("sessions/2026/12/19/evil.jsonl");
    create_threads_db(
        &real_db,
        &[("t-evil", &evil_pane.to_string_lossy(), "Evil")],
    );

    // Symlinked DB -> must NOT open or modify
    let ext_db = tmp.path().join("external.sqlite");
    let ok_rollout = user_home.join("sessions/2026/12/19/ok.jsonl");
    fs::write(&ok_rollout, "{}").unwrap();
    let ok_pane = rt_root
        .join("pane-abc")
        .join("sessions/2026/12/19/ok.jsonl");
    create_threads_db(&ext_db, &[("t-ext", &ok_pane.to_string_lossy(), "Ext")]);
    symlink(&ext_db, user_home.join("state_9.sqlite")).unwrap();

    let report = repair_codex_sqlite_rollout_paths(&user_home, None, Some(&rt_root), &[]);
    assert_eq!(report.scanned, 1);
    assert_eq!(report.repaired, 0);
    assert_eq!(report.skipped, 1);

    // Neither DB was modified
    assert_eq!(
        read_threads_rows(&real_db)[0].1,
        evil_pane.to_string_lossy()
    );
    assert_eq!(read_threads_rows(&ext_db)[0].1, ok_pane.to_string_lossy());
}

#[test]
fn sqlite_repair_fails_open_on_missing_or_unrelated_sqlite_db() {
    let tmp = tempdir().unwrap();
    let user_home = tmp.path().join(".codex");
    fs::create_dir_all(&user_home).unwrap();

    // Missing DB -> zero errors, zero files created
    let r0 = repair_codex_sqlite_rollout_paths(&user_home, None, None, &[]);
    assert_eq!(r0, RolloutRepairReport::default());
    assert!(!user_home.join("state_5.sqlite").exists());

    // DB without `threads` table -> skipped cleanly
    let db_path = user_home.join("state_1.sqlite");
    let conn = Connection::open(&db_path).unwrap();
    conn.execute("CREATE TABLE other (k TEXT)", []).unwrap();
    drop(conn);

    let r1 = repair_codex_sqlite_rollout_paths(&user_home, None, None, &[]);
    assert_eq!(r1, RolloutRepairReport::default());
}

#[test]
fn sqlite_repair_respects_custom_sqlite_home_env_and_config() {
    let tmp = tempdir().unwrap();
    let user_home = tmp.path().join(".codex");
    let custom_env_sq = tmp.path().join("env-sqlite");
    let custom_cfg_sq = tmp.path().join("cfg-sqlite");
    let rt_root = tmp.path().join("state").join("codex-runtime");
    fs::create_dir_all(
        user_home
            .join("sessions")
            .join("2026")
            .join("12")
            .join("19"),
    )
    .unwrap();
    fs::create_dir_all(&custom_env_sq).unwrap();
    fs::create_dir_all(&custom_cfg_sq).unwrap();

    let durable = user_home
        .join("sessions")
        .join("2026")
        .join("12")
        .join("19")
        .join("rollout-custom.jsonl");
    fs::write(&durable, "{}\n").unwrap();
    let pane_path = rt_root
        .join("pane-custom")
        .join("sessions/2026/12/19/rollout-custom.jsonl");

    // 1. CODEX_SQLITE_HOME env var takes precedence
    let env_db = custom_env_sq.join("state_5.sqlite");
    create_threads_db(&env_db, &[("t-env", &pane_path.to_string_lossy(), "Env")]);
    let mut env = BTreeMap::new();
    env.insert(
        "CODEX_SQLITE_HOME".to_string(),
        custom_env_sq.to_string_lossy().into_owned(),
    );
    let r_env = repair_codex_rollouts_for_env(&user_home, None, &env, Some(&rt_root), &[]);
    assert_eq!(r_env.repaired, 1);
    assert_eq!(read_threads_rows(&env_db)[0].1, durable.to_string_lossy());

    // 2. config.toml sqlite_home is respected when env var is unset
    let cfg_db = custom_cfg_sq.join("state_5.sqlite");
    create_threads_db(&cfg_db, &[("t-cfg", &pane_path.to_string_lossy(), "Cfg")]);
    let cfg_text = format!(
        "sqlite_home = {}\n",
        serde_json::to_string(&custom_cfg_sq.to_string_lossy()).unwrap()
    );
    let empty_env = BTreeMap::new();
    let r_cfg =
        repair_codex_rollouts_for_env(&user_home, Some(&cfg_text), &empty_env, Some(&rt_root), &[]);
    assert_eq!(r_cfg.repaired, 1);
    assert_eq!(read_threads_rows(&cfg_db)[0].1, durable.to_string_lossy());
}

#[test]
fn sqlite_repair_works_safely_with_wal_mode_concurrent_reader() {
    let tmp = tempdir().unwrap();
    let user_home = tmp.path().join(".codex");
    let rt_root = tmp.path().join("state").join("codex-runtime");
    fs::create_dir_all(
        user_home
            .join("sessions")
            .join("2026")
            .join("12")
            .join("19"),
    )
    .unwrap();
    let durable = user_home
        .join("sessions")
        .join("2026")
        .join("12")
        .join("19")
        .join("rollout-wal.jsonl");
    fs::write(&durable, "{}\n").unwrap();

    let db_path = user_home.join("state_5.sqlite");
    let pane_path = rt_root
        .join("pane-wal")
        .join("sessions/2026/12/19/rollout-wal.jsonl");
    create_threads_db(
        &db_path,
        &[("t-wal", &pane_path.to_string_lossy(), "WAL Chat")],
    );

    let reader = Connection::open(&db_path).unwrap();
    reader.pragma_update(None, "journal_mode", "WAL").unwrap();
    // Hold an open read statement while repair commits its IMMEDIATE write tx.
    let count: i64 = reader
        .query_row("SELECT COUNT(*) FROM threads", [], |r| r.get(0))
        .unwrap();
    assert_eq!(count, 1);

    let report = repair_codex_sqlite_rollout_paths(&user_home, None, Some(&rt_root), &[]);
    assert_eq!(report.repaired, 1);
    assert_eq!(read_threads_rows(&db_path)[0].1, durable.to_string_lossy());
}

#[cfg(unix)]
#[test]
fn sqlite_repair_refuses_symlinked_intermediate_directory() {
    use std::os::unix::fs::symlink;

    let tmp = tempdir().unwrap();
    let user_home = tmp.path().join(".codex");
    let rt_root = tmp.path().join("state").join("codex-runtime");
    fs::create_dir_all(user_home.join("sessions")).unwrap();
    let outside_dir = tmp.path().join("outside-year");
    fs::create_dir_all(&outside_dir).unwrap();
    fs::write(outside_dir.join("rollout-escape.jsonl"), "{}").unwrap();
    symlink(&outside_dir, user_home.join("sessions/2026")).unwrap();

    let db_path = user_home.join("state_5.sqlite");
    let escape_path = rt_root
        .join("pane-esc")
        .join("sessions/2026/rollout-escape.jsonl");
    create_threads_db(
        &db_path,
        &[("t-esc", &escape_path.to_string_lossy(), "Escape")],
    );

    let report = repair_codex_sqlite_rollout_paths(&user_home, None, Some(&rt_root), &[]);
    assert_eq!(report.repaired, 0);
    assert_eq!(
        read_threads_rows(&db_path)[0].1,
        escape_path.to_string_lossy()
    );
}

#[test]
fn canonicalize_covers_agy_runtime_and_pdd_codex_home_and_rejects_traversal() {
    let user_home = Path::new("home/.codex");
    let rt_root = Path::new("state/codex-runtime");
    let mut existing = HashSet::new();
    existing.insert("home/.codex/sessions/2026/12/18/rollout-agy.jsonl".to_string());
    existing.insert("home/.codex/sessions/2026/12/18/rollout-agy-rt.jsonl".to_string());
    existing.insert("home/.codex/sessions/2026/12/16/rollout-ch.jsonl".to_string());
    existing.insert("home/.codex/archived_sessions/2026/12/16/rollout-ch-arch.jsonl".to_string());
    existing.insert("home/.codex/sessions/2026/12/19/rollout-custom.jsonl".to_string());

    let checker =
        |p: &Path, _: &str, _: &str| existing.contains(&normalize_slashes(&p.to_string_lossy()));

    let r_agy = canonicalize_rollout_path_with_checker(
            "/Users/alice/.local/state/pdd/agy-runtime/session-abc1/home/.codex/sessions/2026/12/18/rollout-agy.jsonl",
            user_home,
            Some(rt_root),
            &[],
            checker,
        );
    assert!(r_agy.rewritten);
    assert_eq!(
        r_agy
            .target_path
            .as_deref()
            .map(normalize_slashes)
            .as_deref(),
        Some("home/.codex/sessions/2026/12/18/rollout-agy.jsonl")
    );

    let r_agy_rt = canonicalize_rollout_path_with_checker(
            "/Users/alice/.local/state/pdd/agy-rt/s-342314af/h/.codex/sessions/2026/12/18/rollout-agy-rt.jsonl",
            user_home,
            Some(rt_root),
            &[],
            checker,
        );
    assert!(r_agy_rt.rewritten);
    assert_eq!(
        r_agy_rt
            .target_path
            .as_deref()
            .map(normalize_slashes)
            .as_deref(),
        Some("home/.codex/sessions/2026/12/18/rollout-agy-rt.jsonl")
    );

    let r_ch = canonicalize_rollout_path_with_checker(
        "/Users/alice/.local/state/pdd/codex-home/sessions/2026/12/16/rollout-ch.jsonl",
        user_home,
        Some(rt_root),
        &[],
        checker,
    );
    assert!(r_ch.rewritten);
    assert_eq!(
        r_ch.target_path
            .as_deref()
            .map(normalize_slashes)
            .as_deref(),
        Some("home/.codex/sessions/2026/12/16/rollout-ch.jsonl")
    );
    let r_ch_arch = canonicalize_rollout_path_with_checker(
            "/Users/alice/.local/state/pdd/codex-home/archived_sessions/2026/12/16/rollout-ch-arch.jsonl",
            user_home,
            Some(rt_root),
            &[],
            checker,
        );
    assert!(r_ch_arch.rewritten);

    let r_custom_ch = canonicalize_rollout_path_with_checker(
        "state/codex-home/sessions/2026/12/19/rollout-custom.jsonl",
        user_home,
        Some(rt_root),
        &[],
        checker,
    );
    assert!(r_custom_ch.rewritten);

    let r_bad_agy = canonicalize_rollout_path_with_checker(
        "state/agy-runtime/../home/.codex/sessions/2026/12/18/rollout-agy.jsonl",
        user_home,
        Some(rt_root),
        &[],
        checker,
    );
    assert!(!r_bad_agy.rewritten);
    assert_eq!(r_bad_agy.reason, CanonicalizeReason::UnsafePath);

    let r_unrel = canonicalize_rollout_path_with_checker(
        "/Users/alice/my-pdd/codex-home/sessions/2026/12/16/rollout-ch.jsonl",
        user_home,
        Some(rt_root),
        &[],
        checker,
    );
    assert!(!r_unrel.rewritten);
    assert_eq!(r_unrel.reason, CanonicalizeReason::NotRuntimePath);
}

#[test]
fn sqlite_repair_also_heals_rollout_migration_skipped_rollouts_atomically() {
    let tmp = tempdir().unwrap();
    let user_codex = tmp.path().join(".codex");
    let durable_a = user_codex
        .join("sessions")
        .join("2026")
        .join("12")
        .join("18")
        .join("rollout-a.jsonl");
    let durable_b = user_codex
        .join("sessions")
        .join("2026")
        .join("12")
        .join("16")
        .join("rollout-b.jsonl");
    let durable_agy = user_codex
        .join("sessions")
        .join("2026")
        .join("12")
        .join("17")
        .join("rollout-agy.jsonl");
    fs::create_dir_all(durable_a.parent().unwrap()).unwrap();
    fs::create_dir_all(durable_b.parent().unwrap()).unwrap();
    fs::create_dir_all(durable_agy.parent().unwrap()).unwrap();
    fs::write(&durable_a, "{}\n").unwrap();
    fs::write(&durable_b, "{}\n").unwrap();
    fs::write(&durable_agy, "{}\n").unwrap();

    let db_path = user_codex.join("state_5.sqlite");
    let conn = Connection::open(&db_path).unwrap();
    conn.execute_batch(
        "CREATE TABLE threads (
                id TEXT PRIMARY KEY,
                rollout_path TEXT NOT NULL,
                title TEXT NOT NULL
            );
            CREATE TABLE rollout_migration_skipped_rollouts (
                migration_id TEXT NOT NULL,
                rollout_path TEXT NOT NULL,
                rollout_size_bytes INTEGER NOT NULL,
                rollout_modified_at_ns INTEGER NOT NULL,
                skip_reason TEXT NOT NULL,
                skipped_at INTEGER NOT NULL,
                PRIMARY KEY (migration_id, rollout_path)
            );",
    )
    .unwrap();

    let dead_pane = tmp
        .path()
        .join("state/codex-runtime/pane-dead1/sessions/2026/12/18/rollout-a.jsonl");
    let dead_ch = tmp
        .path()
        .join("state/pdd/codex-home/sessions/2026/12/16/rollout-b.jsonl");
    let dead_agy = tmp
        .path()
        .join("state/pdd/agy-runtime/session-z9/home/.codex/sessions/2026/12/17/rollout-agy.jsonl");

    conn.execute(
        "INSERT INTO threads (id, rollout_path, title) VALUES (?1, ?2, ?3)",
        params!["thr-agy", dead_agy.to_string_lossy(), "AGY Chat"],
    )
    .unwrap();
    conn.execute(
        "INSERT INTO rollout_migration_skipped_rollouts VALUES ('mig-1', ?1, 10, 100, 'err', 1)",
        params![dead_pane.to_string_lossy()],
    )
    .unwrap();
    conn.execute(
        "INSERT INTO rollout_migration_skipped_rollouts VALUES ('mig-2', ?1, 10, 100, 'err', 1)",
        params![dead_ch.to_string_lossy()],
    )
    .unwrap();
    conn.execute(
        "INSERT INTO rollout_migration_skipped_rollouts VALUES ('mig-2', ?1, 10, 100, 'err', 2)",
        params![durable_b.to_string_lossy()],
    )
    .unwrap();
    drop(conn);

    let report = repair_codex_sqlite_rollout_paths(&user_codex, None, None, &[]);
    assert_eq!(report.repaired, 1);
    assert_eq!(report.skipped_rollouts_repaired, 1);
    assert_eq!(report.skipped_rollout_updates.len(), 1);
    assert_eq!(report.skipped_rollout_updates[0].migration_id, "mig-1");
    assert_eq!(
        report.skipped_rollout_updates[0].new_path,
        durable_a.to_string_lossy()
    );

    let rows = read_threads_rows(&db_path);
    assert_eq!(rows[0].1, durable_agy.to_string_lossy());

    let conn = Connection::open(&db_path).unwrap();
    let mut stmt = conn
            .prepare("SELECT migration_id, rollout_path FROM rollout_migration_skipped_rollouts ORDER BY migration_id, rollout_path")
            .unwrap();
    let sk_rows: Vec<(String, String)> = stmt
        .query_map([], |r| Ok((r.get(0)?, r.get(1)?)))
        .unwrap()
        .map(Result::unwrap)
        .collect();
    assert_eq!(sk_rows.len(), 3, "no row may ever be dropped: {sk_rows:?}");
    assert!(sk_rows.contains(&("mig-1".into(), durable_a.to_string_lossy().into_owned())));
    assert!(sk_rows.contains(&("mig-2".into(), durable_b.to_string_lossy().into_owned())));
}

#[test]
fn sweep_orphaned_pane_dirs_respects_live_pids_current_pane_legacy_age_and_symlinks() {
    let tmp = tempdir().unwrap();
    let rt_root = tmp.path().join("codex-runtime");
    fs::create_dir_all(&rt_root).unwrap();

    let dead_pid_dir = rt_root.join("pane-deadpid");
    fs::create_dir_all(&dead_pid_dir).unwrap();
    write_pane_pid_marker(&dead_pid_dir, 9001).unwrap();

    let live_pid_dir = rt_root.join("pane-livepid");
    fs::create_dir_all(&live_pid_dir).unwrap();
    write_pane_pid_marker(&live_pid_dir, 9002).unwrap();

    let current_dir = rt_root.join("pane-current");
    fs::create_dir_all(&current_dir).unwrap();
    write_pane_pid_marker(&current_dir, 9003).unwrap();

    let legacy_fresh = rt_root.join("pane-legacyfresh");
    fs::create_dir_all(&legacy_fresh).unwrap();

    let non_pane = rt_root.join("pdd-codex-501");
    fs::create_dir_all(&non_pane).unwrap();

    #[cfg(unix)]
    let external_victim = {
        let v = tmp.path().join("external-victim");
        fs::create_dir_all(&v).unwrap();
        fs::write(v.join("keep.txt"), b"important").unwrap();
        std::os::unix::fs::symlink(&v, rt_root.join("pane-symlink")).unwrap();
        v
    };

    let removed = sweep_orphaned_codex_pane_dirs_with(
        &rt_root,
        Some(&current_dir),
        3600,
        |pid| pid == 9002,
        |_| {},
    );
    assert_eq!(removed, 1);
    assert!(!dead_pid_dir.exists(), "dead PID pane must be swept");
    assert!(live_pid_dir.exists(), "live PID pane must be kept");
    assert!(current_dir.exists(), "current pane must be kept");
    assert!(legacy_fresh.exists(), "fresh legacy pane must be kept");
    assert!(non_pane.exists(), "non-pane runtime dir must be kept");
    #[cfg(unix)]
    {
        assert!(rt_root.join("pane-symlink").symlink_metadata().is_ok());
        assert!(external_victim.join("keep.txt").is_file());
    }

    let removed_legacy = sweep_orphaned_codex_pane_dirs_with(
        &rt_root,
        Some(&current_dir),
        0,
        |pid| pid == 9002,
        |_| {},
    );
    assert_eq!(removed_legacy, 1);
    assert!(!legacy_fresh.exists());
    assert!(live_pid_dir.exists());
    assert!(current_dir.exists());
}

#[test]
fn filter_hook_state_writeback_strips_temp_paths_and_preserves_user_and_plugin_hooks() {
    let env = BTreeMap::new();
    let keys = vec![
            "/Users/alice/.codex/hooks.json:session_start:0:0".to_string(),
            "gitkraken-hooks@gitkraken:hooks/hooks.json:session_start:0:0".to_string(),
            "/Users/alice/.local/state/pdd/codex-runtime/pane-rsvJk9/hooks.json:session_start:2:0".to_string(),
            "/Users/alice/.local/state/pdd/codex-runtime/pdd-codex-pin-7/hooks.json:session_start:0:0".to_string(),
            "/Users/alice/.local/state/pdd/codex-runtime/pdd-codex-501/hooks.json:session_start:0:0".to_string(),
            "/Users/alice/.local/state/pdd/agy-runtime/session-abc/home/.codex/hooks.json:session_start:0:0".to_string(),
            "/Users/alice/.local/state/pdd/agy-rt/s-1234abcd/h/.codex/hooks.json:session_start:0:0".to_string(),
            "/Users/alice/.local/state/pdd/codex-home/hooks.json:session_start:0:0".to_string(),
            "/tmp/custom-active-rt/hooks.json:session_start:1:0".to_string(),
        ];
    let res = filter_codex_hook_state_writeback(
        Path::new("/Users/alice/.codex"),
        Some(Path::new("/tmp/custom-active-rt")),
        &keys,
        &env,
    );
    assert_eq!(
        res.keep,
        vec![
            "/Users/alice/.codex/hooks.json:session_start:0:0",
            "gitkraken-hooks@gitkraken:hooks/hooks.json:session_start:0:0",
        ]
    );
    assert_eq!(res.strip.len(), 7);
}
