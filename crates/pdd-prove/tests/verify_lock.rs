//! Concurrency contract for `pdd prove` in one worktree (ENG-017 / #3960).
//!
//! These tests drive the real OS advisory lock with real threads and child
//! processes. They never need a POSIX shell, so they also run on Windows.

use pdd_prove::verify_lock::{
    acquire_at, acquire_for_worktree, git_dir_for_worktree, VerifyLockError, LOCK_FILE_NAME,
};
use pdd_prove::{
    run_prove_with_options, ProveOptions, ProveRequest, EXIT_NOT_PROVED, EXIT_PROVED,
    OUTCOME_NOT_PROVED, OUTCOME_PROVED,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

const HELPER_HOLDER: &str = "lock_holder_helper_process";
const HELPER_SLEEPER: &str = "sleeper_helper_process";

fn git(root: &Path, args: &[&str]) {
    let status = Command::new("git")
        .args(args)
        .current_dir(root)
        .status()
        .unwrap();
    assert!(
        status.success(),
        "git {args:?} failed in {}",
        root.display()
    );
}

fn init_git_repo(dir: &Path) {
    git(dir, &["init", "-q", "-b", "main"]);
    git(dir, &["config", "user.email", "test@example.com"]);
    git(dir, &["config", "user.name", "Test User"]);
    fs::write(dir.join("tracked.txt"), "base\n").unwrap();
    git(dir, &["add", "-A"]);
    git(dir, &["commit", "-q", "-m", "base"]);
}

fn temp_git_dir(tmp: &Path) -> PathBuf {
    let git_dir = tmp.join("gitdir");
    fs::create_dir_all(&git_dir).unwrap();
    git_dir
}

fn env_map() -> BTreeMap<String, String> {
    std::env::vars().collect()
}

fn prove_with(root: &Path, extra_env: &[(&str, &str)]) -> pdd_prove::ProveOutput {
    let mut env = env_map();
    env.remove("PDD_PROVE_LOCK_WAIT_SECS");
    for (key, value) in extra_env {
        env.insert((*key).to_string(), (*value).to_string());
    }
    run_prove_with_options(
        &ProveRequest {
            cwd: root,
            base: Some("main"),
            test: None,
            expect: None,
            overlay: None,
            setup: None,
            timeout_minutes: 2,
            json: true,
            env: &env,
        },
        &ProveOptions {
            focused: true,
            ..ProveOptions::default()
        },
    )
}

fn prove(root: &Path) -> pdd_prove::ProveOutput {
    prove_with(root, &[])
}

fn wait_for_file(path: &Path, limit: Duration) {
    let started = Instant::now();
    while !path.exists() {
        assert!(
            started.elapsed() < limit,
            "helper never wrote {}",
            path.display()
        );
        thread::sleep(Duration::from_millis(25));
    }
}

fn spawn_helper(test_name: &str, extra_env: &[(&str, &Path)]) -> Child {
    let mut cmd = Command::new(std::env::current_exe().unwrap());
    cmd.args(["--exact", test_name, "--nocapture"]);
    for (key, value) in extra_env {
        cmd.env(key, value);
    }
    cmd.spawn().expect("spawn helper test process")
}

/// Fixture: two verifiers enter the same critical section; the lock must keep
/// them from ever overlapping. Returns the maximum number seen inside.
fn run_overlap_fixture(use_lock: bool) -> usize {
    let tmp = tempdir().unwrap();
    let git_dir = temp_git_dir(tmp.path());
    let worktree = tmp.path().join("wt");
    let active = Arc::new(AtomicUsize::new(0));
    let max_seen = Arc::new(AtomicUsize::new(0));
    let barrier = Arc::new(Barrier::new(2));

    let mut handles = Vec::new();
    for _ in 0..2 {
        let git_dir = git_dir.clone();
        let worktree = worktree.clone();
        let active = Arc::clone(&active);
        let max_seen = Arc::clone(&max_seen);
        let barrier = Arc::clone(&barrier);
        handles.push(thread::spawn(move || {
            barrier.wait();
            let _guard =
                use_lock.then(|| acquire_at(&git_dir, &worktree, Duration::from_secs(20)).unwrap());
            let now = active.fetch_add(1, Ordering::SeqCst) + 1;
            max_seen.fetch_max(now, Ordering::SeqCst);
            thread::sleep(Duration::from_millis(150));
            active.fetch_sub(1, Ordering::SeqCst);
        }));
    }
    for handle in handles {
        handle.join().unwrap();
    }
    max_seen.load(Ordering::SeqCst)
}

#[test]
fn two_verifications_on_one_worktree_never_overlap() {
    // Negative control: the fixture really does observe overlap without a lock.
    assert_eq!(
        run_overlap_fixture(false),
        2,
        "fixture cannot detect overlap"
    );
    assert_eq!(
        run_overlap_fixture(true),
        1,
        "two verifications entered the same worktree at once"
    );
}

#[test]
fn contended_wait_is_bounded_and_names_the_holder() {
    let tmp = tempdir().unwrap();
    let git_dir = temp_git_dir(tmp.path());
    let worktree = tmp.path().join("wt");
    let held = acquire_at(&git_dir, &worktree, Duration::from_secs(5)).unwrap();

    let started = Instant::now();
    let err = acquire_at(&git_dir, &worktree, Duration::from_millis(300)).unwrap_err();
    let elapsed = started.elapsed();
    assert!(
        elapsed >= Duration::from_millis(300),
        "returned early: {elapsed:?}"
    );
    assert!(
        elapsed < Duration::from_secs(10),
        "wait was not bounded: {elapsed:?}"
    );

    let message = err.to_string();
    assert!(message.contains("already verifying"), "{message}");
    assert!(message.contains(LOCK_FILE_NAME), "{message}");
    assert!(
        message.contains(&format!("pid {}", std::process::id())),
        "{message}"
    );
    assert!(message.contains("holding for"), "{message}");
    assert!(message.contains("Fix:"), "{message}");

    drop(held);
    let again = acquire_at(&git_dir, &worktree, Duration::from_secs(5)).unwrap();
    drop(again);
}

#[test]
fn panic_releases_the_lock() {
    let tmp = tempdir().unwrap();
    let git_dir = temp_git_dir(tmp.path());
    let worktree = tmp.path().join("wt");
    let panic_git_dir = git_dir.clone();
    let panic_worktree = worktree.clone();
    let result = std::panic::catch_unwind(move || {
        let _guard = acquire_at(&panic_git_dir, &panic_worktree, Duration::from_secs(5)).unwrap();
        panic!("verification panicked while holding the lock");
    });
    assert!(result.is_err());
    let again = acquire_at(&git_dir, &worktree, Duration::from_secs(5)).unwrap();
    drop(again);
}

#[test]
fn terminated_holder_process_releases_the_lock() {
    let tmp = tempdir().unwrap();
    let git_dir = temp_git_dir(tmp.path());
    let worktree = tmp.path().join("wt");
    let ready = tmp.path().join("ready");
    let mut child = spawn_helper(
        HELPER_HOLDER,
        &[
            ("PDD_TEST_LOCK_HOLDER", &git_dir),
            ("PDD_TEST_LOCK_READY", &ready),
        ],
    );
    wait_for_file(&ready, Duration::from_secs(30));

    // A live child owns the lock and its pid shows up in diagnostics.
    let busy = acquire_at(&git_dir, &worktree, Duration::ZERO).unwrap_err();
    let message = busy.to_string();
    assert!(
        message.contains(&format!("pid {}", child.id())),
        "{message}"
    );

    child.kill().unwrap();
    child.wait().unwrap();

    let started = Instant::now();
    let again = acquire_at(&git_dir, &worktree, Duration::from_secs(10)).unwrap();
    assert!(
        started.elapsed() < Duration::from_secs(10),
        "terminated holder kept the lock"
    );
    drop(again);
}

#[test]
fn child_process_does_not_retain_the_lock() {
    let tmp = tempdir().unwrap();
    let git_dir = temp_git_dir(tmp.path());
    let worktree = tmp.path().join("wt");
    let held = acquire_at(&git_dir, &worktree, Duration::from_secs(5)).unwrap();
    let mut child = spawn_helper(HELPER_SLEEPER, &[("PDD_TEST_SLEEPER", Path::new("1"))]);
    thread::sleep(Duration::from_millis(250));

    drop(held);
    let again = acquire_at(&git_dir, &worktree, Duration::from_secs(5)).unwrap();
    drop(again);

    child.kill().unwrap();
    child.wait().unwrap();
}

#[test]
fn separate_worktrees_use_separate_locks_and_subdirs_share_one() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    init_git_repo(&repo);
    let linked = tmp.path().join("linked");
    git(
        &repo,
        &[
            "worktree",
            "add",
            "--detach",
            linked.to_str().unwrap(),
            "main",
        ],
    );

    let main_git_dir = git_dir_for_worktree(&repo).unwrap();
    let linked_git_dir = git_dir_for_worktree(&linked).unwrap();
    assert_ne!(
        main_git_dir, linked_git_dir,
        "worktrees must not share a lock"
    );

    let subdir = repo.join("nested");
    fs::create_dir_all(&subdir).unwrap();
    assert_eq!(
        git_dir_for_worktree(&subdir).unwrap(),
        main_git_dir,
        "subdirectories must share their worktree's lock"
    );

    let held = acquire_at(&main_git_dir, &repo, Duration::from_secs(5)).unwrap();
    let other =
        acquire_for_worktree(&linked, Duration::from_millis(500)).expect("linked worktree blocked");
    drop(other);
    let same = acquire_at(&main_git_dir, &repo, Duration::ZERO).unwrap_err();
    assert!(matches!(same, VerifyLockError::Busy { .. }), "{same:?}");
    drop(held);
}

#[test]
fn runner_fails_closed_while_locked_and_runs_after_release() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path();
    init_git_repo(repo);
    let git_dir = git_dir_for_worktree(repo).unwrap();
    let held = acquire_at(&git_dir, repo, Duration::from_secs(5)).unwrap();

    let blocked = prove_with(repo, &[("PDD_PROVE_LOCK_WAIT_SECS", "0")]);

    assert_eq!(blocked.exit_code, EXIT_NOT_PROVED, "{:?}", blocked.receipt);
    assert_eq!(blocked.outcome, OUTCOME_NOT_PROVED);
    let receipt = blocked.receipt.expect("lock failure must emit a receipt");
    let reasons = receipt["notProvedReasons"].to_string();
    assert!(reasons.contains("already verifying"), "{reasons}");
    assert_eq!(receipt["baseRef"].as_str(), Some("main"));

    drop(held);
    let proved = prove(repo);
    assert_eq!(proved.exit_code, EXIT_PROVED, "{:?}", proved.receipt);
    assert_eq!(proved.outcome, OUTCOME_PROVED);

    // A not-proved run (unmapped surface) releases the lock too.
    fs::write(repo.join("tracked.txt"), "changed\n").unwrap();
    let not_proved = prove(repo);
    assert_eq!(not_proved.exit_code, EXIT_NOT_PROVED);
    let after = acquire_at(&git_dir, repo, Duration::ZERO).expect("failed run kept the lock");
    drop(after);
}

#[test]
fn invalid_lock_wait_value_fails_with_a_clear_diagnostic() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path();
    init_git_repo(repo);
    let out = prove_with(repo, &[("PDD_PROVE_LOCK_WAIT_SECS", "soon")]);
    assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{:?}", out.receipt);
    let receipt = out.receipt.expect("invalid wait must emit a receipt");
    let reasons = receipt["notProvedReasons"].to_string();
    assert!(reasons.contains("PDD_PROVE_LOCK_WAIT_SECS"), "{reasons}");
    assert!(reasons.contains("whole number"), "{reasons}");
}

// ---- helper processes: real child processes reusing this test binary ----

/// Child process used by `terminated_holder_process_releases_the_lock`.
#[test]
fn lock_holder_helper_process() {
    let Some(git_dir) = std::env::var_os("PDD_TEST_LOCK_HOLDER") else {
        return;
    };
    let ready = PathBuf::from(std::env::var("PDD_TEST_LOCK_READY").unwrap());
    let _guard = acquire_at(
        Path::new(&git_dir),
        Path::new("helper-worktree"),
        Duration::from_secs(30),
    )
    .unwrap();
    fs::write(&ready, b"ready").unwrap();
    thread::sleep(Duration::from_secs(60));
}

/// Child process used by `child_process_does_not_retain_the_lock`.
#[test]
fn sleeper_helper_process() {
    if std::env::var_os("PDD_TEST_SLEEPER").is_none() {
        return;
    }
    thread::sleep(Duration::from_secs(30));
}
