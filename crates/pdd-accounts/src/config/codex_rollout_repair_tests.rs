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
    let env_home = resolve_codex_sqlite_home_dir(&user_home, None, &[], tmp.path(), &env).unwrap();
    let r_env = repair_codex_sqlite_rollout_paths(&user_home, Some(&env_home), Some(&rt_root), &[]);
    assert_eq!(r_env.repaired, 1);
    assert_eq!(read_threads_rows(&env_db)[0].1, durable.to_string_lossy());

    // 2. The configured index takes precedence over the fallback environment.
    let cfg_db = custom_cfg_sq.join("state_5.sqlite");
    create_threads_db(&cfg_db, &[("t-cfg", &pane_path.to_string_lossy(), "Cfg")]);
    let cfg_text = format!(
        "sqlite_home = {}\n",
        serde_json::to_string(&custom_cfg_sq.to_string_lossy()).unwrap()
    );
    let cfg_home =
        resolve_codex_sqlite_home_dir(&user_home, Some(&cfg_text), &[], tmp.path(), &env).unwrap();
    let r_cfg = repair_codex_sqlite_rollout_paths(&user_home, Some(&cfg_home), Some(&rt_root), &[]);
    assert_eq!(r_cfg.repaired, 1);
    assert_eq!(read_threads_rows(&cfg_db)[0].1, durable.to_string_lossy());

    let custom_cli_sq = tmp.path().join("cli-index");
    fs::create_dir(&custom_cli_sq).unwrap();
    let cli_db = custom_cli_sq.join("state_5.sqlite");
    create_threads_db(&cli_db, &[("t-cli", pane_path.to_str().unwrap(), "CLI")]);
    let args = [
        "-c".to_string(),
        format!(
            "sqlite_home={}",
            serde_json::to_string(&custom_cli_sq).unwrap()
        ),
    ];
    let cli_home =
        resolve_codex_sqlite_home_dir(&user_home, Some(&cfg_text), &args, tmp.path(), &env)
            .unwrap();
    assert_eq!(cli_home, custom_cli_sq);
    let report =
        repair_codex_sqlite_rollout_paths(&user_home, Some(&cli_home), Some(&rt_root), &[]);
    assert_eq!(report.repaired, 1);
    assert_eq!(read_threads_rows(&cli_db)[0].1, durable.to_string_lossy());
    assert_eq!(
        resolve_codex_sqlite_home_dir(
            &user_home,
            Some(&cfg_text),
            &["--profile=user".into()],
            tmp.path(),
            &env
        ),
        None,
    );
    assert_eq!(
        resolve_codex_sqlite_home_dir(
            &user_home,
            Some("sqlite_home = 'relative'"),
            &[],
            tmp.path(),
            &env
        ),
        None,
    );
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
    reader.execute_batch("BEGIN").unwrap();
    let count: i64 = reader
        .query_row("SELECT COUNT(*) FROM threads", [], |r| r.get(0))
        .unwrap();
    assert_eq!(count, 1);

    let report = repair_codex_sqlite_rollout_paths(&user_home, None, Some(&rt_root), &[]);
    assert_eq!(report.repaired, 1);
    reader.execute_batch("COMMIT").unwrap();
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
            "/example/.local/state/pdd/agy-runtime/session-abc1/home/.codex/sessions/2026/12/18/rollout-agy.jsonl",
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
            "/example/.local/state/pdd/agy-rt/s-342314af/h/.codex/sessions/2026/12/18/rollout-agy-rt.jsonl",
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
        "/example/.local/state/pdd/codex-home/sessions/2026/12/16/rollout-ch.jsonl",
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
        "/example/.local/state/pdd/codex-home/archived_sessions/2026/12/16/rollout-ch-arch.jsonl",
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
        "/example/my-pdd/codex-home/sessions/2026/12/16/rollout-ch.jsonl",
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

#[cfg(unix)]
#[test]
fn sweep_requires_a_dead_launcher_and_codex_child_with_a_known_index() {
    let tmp = tempdir().unwrap();
    let rt_root = tmp.path().join("codex-runtime");
    fs::create_dir_all(&rt_root).unwrap();

    let dead_pid_dir = rt_root.join("pane-deadpid");
    fs::create_dir_all(&dead_pid_dir).unwrap();
    write_pane_pid_marker(&dead_pid_dir, 9001, 0, Some(tmp.path()), Some(9007)).unwrap();

    let live_pid_dir = rt_root.join("pane-livepid");
    fs::create_dir_all(&live_pid_dir).unwrap();
    write_pane_pid_marker(&live_pid_dir, 9002, 0, Some(tmp.path()), Some(9007)).unwrap();

    let current_dir = rt_root.join("pane-current");
    fs::create_dir_all(&current_dir).unwrap();
    write_pane_pid_marker(&current_dir, 9003, 0, Some(tmp.path()), Some(9007)).unwrap();

    let legacy_fresh = rt_root.join("pane-legacyfresh");
    fs::create_dir_all(&legacy_fresh).unwrap();

    let other_index_pane = rt_root.join("pane-other-index");
    fs::create_dir_all(&other_index_pane).unwrap();
    write_pane_pid_marker(
        &other_index_pane,
        9004,
        0,
        Some(&tmp.path().join("alternate")),
        Some(9007),
    )
    .unwrap();

    let unresolved_pane = rt_root.join("pane-unknown-index");
    fs::create_dir_all(&unresolved_pane).unwrap();
    write_pane_pid_marker(&unresolved_pane, 9005, 0, None, Some(9007)).unwrap();

    let live_child_pane = rt_root.join("pane-live-child");
    fs::create_dir_all(&live_child_pane).unwrap();
    write_pane_pid_marker(&live_child_pane, 9006, 0, Some(tmp.path()), Some(9002)).unwrap();

    let pending_child_pane = rt_root.join("pane-pending-child");
    fs::create_dir_all(&pending_child_pane).unwrap();
    write_pane_pid_marker(&pending_child_pane, 9008, 0, Some(tmp.path()), None).unwrap();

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
        |index| index == tmp.path(),
        |pid| pid == 9002,
        || RolloutRepairReport {
            clean: true,
            ..Default::default()
        },
        |_, _| true,
    );
    assert_eq!(removed, 1);
    assert!(!dead_pid_dir.exists(), "dead PID pane must be swept");
    assert!(live_pid_dir.exists(), "live PID pane must be kept");
    assert!(current_dir.exists(), "current pane must be kept");
    assert!(legacy_fresh.exists(), "fresh legacy pane must be kept");
    assert!(non_pane.exists(), "non-pane runtime dir must be kept");
    assert!(
        other_index_pane.is_dir(),
        "another index can still refer to its pane"
    );
    assert!(unresolved_pane.is_dir(), "unknown index was never checked");
    #[cfg(unix)]
    {
        assert!(rt_root.join("pane-symlink").symlink_metadata().is_ok());
        assert!(external_victim.join("keep.txt").is_file());
    }

    assert!(
        live_child_pane.is_dir(),
        "a live Codex child keeps the pane"
    );
    assert!(
        pending_child_pane.is_dir(),
        "an unverified child has to be retained"
    );
}

#[test]
fn zero_repair_scan_can_run_while_another_connection_holds_the_write_reservation() {
    let tmp = tempdir().unwrap();
    let home = tmp.path();
    let db = home.join("state_1.sqlite");
    let durable = home.join("sessions/rollout.jsonl");
    create_threads_db(
        &db,
        &[("thread", durable.to_str().unwrap(), "Existing chat")],
    );
    let mut writer = Connection::open(&db).unwrap();
    let _tx = writer
        .transaction_with_behavior(TransactionBehavior::Immediate)
        .unwrap();

    let probe = open_state_db(&db, OpenFlags::SQLITE_OPEN_READ_ONLY).unwrap();
    assert!(probe.is_readonly(rusqlite::DatabaseName::Main).unwrap());
    let report = repair_codex_sqlite_rollout_paths(home, None, None, &[]);
    assert!(report.clean);
    assert_eq!(report.scanned, 1);
    assert_eq!(report.repaired, 0);
    assert!(!home.join("state_1.sqlite-wal").exists());
    assert!(!home.join("state_1.sqlite-journal").exists());
}

#[cfg(unix)]
#[test]
fn failed_skipped_and_unresolved_repairs_keep_panes() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join(".codex");
    let sessions = home.join("sessions");
    let root = tmp.path().join("codex-runtime");
    let pane = root.join("pane-orphan");
    fs::create_dir_all(&sessions).unwrap();
    fs::create_dir_all(&pane).unwrap();
    write_pane_pid_marker(&pane, 9001, 0, Some(&home), Some(9002)).unwrap();

    let db = home.join("state_1.sqlite");
    let old_path = pane.join("sessions/rollout.jsonl");
    let sweep = || {
        sweep_orphaned_codex_pane_dirs_with(
            &root,
            None,
            |index| index == home,
            |_| false,
            || repair_codex_sqlite_rollout_paths(&home, None, Some(&root), &[]),
            |_, _| true,
        )
    };
    assert_eq!(sweep(), 0, "no database was checked");
    fs::write(&db, "invalid SQLite").unwrap();
    assert_eq!(sweep(), 0, "database read failed");
    fs::remove_file(&db).unwrap();

    create_threads_db(
        &db,
        &[("thread", old_path.to_str().unwrap(), "Existing chat")],
    );
    assert_eq!(sweep(), 0, "the indexed durable file is missing");
    assert!(pane.is_dir());

    fs::write(sessions.join("rollout.jsonl"), "chat").unwrap();
    let conn = Connection::open(&db).unwrap();
    conn.execute_batch(
        "CREATE TABLE rollout_migration_skipped_rollouts (migration_id TEXT, rollout_path TEXT);
         CREATE TRIGGER reject_repair BEFORE UPDATE ON rollout_migration_skipped_rollouts
         BEGIN SELECT RAISE(ABORT, 'test error'); END;",
    )
    .unwrap();
    conn.execute(
        "INSERT INTO rollout_migration_skipped_rollouts VALUES ('migration', ?1)",
        params![old_path.to_str()],
    )
    .unwrap();
    assert_eq!(sweep(), 0, "transaction failed in the second table");
    assert!(pane.is_dir());
    assert_eq!(read_threads_rows(&db)[0].1, old_path.to_str().unwrap());

    conn.execute_batch("DROP TRIGGER reject_repair").unwrap();
    assert_eq!(sweep(), 1, "both indexes were repaired");
    assert!(!pane.exists());
}

#[test]
fn windows_paths_match_drive_unc_and_verbatim_spellings() {
    let cases = [
        (
            r"C:\state\codex-runtime\pane-one\sessions\rollout.jsonl",
            r"C:\example\.codex",
            r"C:\state\codex-runtime",
            "C:/example/.codex/sessions/rollout.jsonl",
        ),
        (
            r"\\?\C:\state\codex-runtime\pane-one\sessions\rollout.jsonl",
            r"C:\example\.codex",
            "C:/state/codex-runtime",
            "C:/example/.codex/sessions/rollout.jsonl",
        ),
        (
            r"\\?\UNC\host\share\codex-runtime\pane-one\sessions\rollout.jsonl",
            r"\\host\share\.codex",
            "//host/share/codex-runtime",
            "//host/share/.codex/sessions/rollout.jsonl",
        ),
    ];
    for (old, home, root, expected) in cases {
        let result = canonicalize_rollout_path_with_checker(
            old,
            Path::new(home),
            Some(Path::new(root)),
            &[],
            |_, _, _| true,
        );
        assert_eq!(
            result
                .target_path
                .as_deref()
                .map(|path| normalize_path(path)),
            Some(expected.into())
        );
    }
}

#[test]
fn duplicate_migration_target_needs_no_write_and_keeps_its_pane_reference() {
    let tmp = tempdir().unwrap();
    let home = tmp.path();
    let runtime = home.join("codex-runtime");
    let pane = runtime.join("pane-duplicate");
    let durable = home.join("sessions/rollout.jsonl");
    let old = pane.join("sessions/rollout.jsonl");
    fs::create_dir_all(durable.parent().unwrap()).unwrap();
    fs::write(&durable, "chat").unwrap();
    let db = home.join("state_1.sqlite");
    create_threads_db(&db, &[]);
    let mut writer = Connection::open(&db).unwrap();
    writer
        .execute_batch(
            "CREATE TABLE rollout_migration_skipped_rollouts (
            migration_id TEXT, rollout_path TEXT, PRIMARY KEY (migration_id, rollout_path)
         );",
        )
        .unwrap();
    for path in [&durable, &old] {
        writer
            .execute(
                "INSERT INTO rollout_migration_skipped_rollouts VALUES ('migration', ?1)",
                [path.to_str().unwrap()],
            )
            .unwrap();
    }
    let _tx = writer
        .transaction_with_behavior(TransactionBehavior::Immediate)
        .unwrap();

    let report = repair_codex_sqlite_rollout_paths(home, None, Some(&runtime), &[]);
    assert!(report.clean, "a known duplicate requires no write lock");
    assert_eq!(report.skipped_rollouts_repaired, 0);
    assert!(
        !report.can_remove_pane(&pane),
        "the duplicate row still refers to the pane"
    );
}
