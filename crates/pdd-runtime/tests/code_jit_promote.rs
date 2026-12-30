// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use pdd_core::code_jit::*;
use pdd_runtime::code_jit::{
    builder::*, cache::revision, frequency::*, patch_store::accept_pending_patch,
};
use std::{
    fs, io,
    path::Path,
    process::Command,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Barrier, Mutex,
    },
    thread,
    time::{Duration, Instant, SystemTime},
};
use tempfile::TempDir;

#[cfg(unix)]
#[path = "../../test-support/executable.rs"]
mod test_executable;
const OWNER: &str = "prompts/add.prompt.md";
const TARGET: &str = "math/add.py";
fn binding() -> Binding {
    Binding {
        kind: "cli".into(),
        start: vec!["python3".into(), TARGET.into()],
        build: vec![],
        env: vec![],
    }
}
fn open(root: &Path, home: &Path) -> Workspace {
    Workspace::at(root, home, [(OWNER.into(), binding())].into()).unwrap()
}
fn project() -> (TempDir, Workspace, Unit) {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("live");
    fs::create_dir_all(root.join("prompts")).unwrap();
    for (p, s) in [
        (OWNER, "1\n"),
        ("contract", "integer"),
        ("helper", "uncommitted"),
        ("pdd.json", "{}"),
    ] {
        fs::write(root.join(p), s).unwrap();
        fs::File::open(root.join(p))
            .unwrap()
            .set_modified(SystemTime::now() - Duration::from_secs(60))
            .unwrap();
    }
    for dir in [".git", "target", "node_modules"] {
        fs::create_dir(root.join(dir)).unwrap();
    }
    let ws = open(&root, &tmp.path().join("home"));
    ws.approve().unwrap();
    let unit = Unit::new(
        Some(OWNER.into()),
        ["contract".into()].into(),
        Default::default(),
        ["helper".into(), "pdd.json".into()].into(),
    );
    (tmp, ws, unit)
}
fn explicit() -> Options {
    Options {
        explicit: true,
        ..Default::default()
    }
}

// A tiny integer-prompt compiler and executable Story suite. The Python program
// must actually return the right value for every input before it can land.
#[derive(Default)]
struct Calculator {
    calls: AtomicUsize,
    suites: AtomicUsize,
    requests: Mutex<Vec<serde_json::Value>>,
    config: bool,
    broken: bool,
    modules: bool,
    extra_input: Option<&'static str>,
    verify_edit: Option<&'static str>,
    edit: Option<std::path::PathBuf>,
    reference_override: Mutex<Option<String>>,
}
impl Adapter for Calculator {
    fn generate(&self, copy: &Path, r: &Request, _: &dyn Fn() -> bool) -> io::Result<Generated> {
        self.calls.fetch_add(1, Ordering::SeqCst);
        self.requests.lock().unwrap().push(serde_json::to_value(r)?);
        assert_eq!(fs::read_to_string(copy.join(OWNER))?, r.prompt);
        assert_eq!(fs::read_to_string(copy.join("helper"))?, "uncommitted");
        for dir in [".git", "target", "node_modules"] {
            assert!(!copy.join(dir).exists())
        }
        let n = r.prompt.trim().parse::<i32>().unwrap() + i32::from(self.broken);
        let mut files = std::collections::BTreeMap::from([(
            TARGET.into(),
            format!("# Prompt: {OWNER}\nimport sys\nprint(int(sys.argv[1])+{n})\n"),
        )]);
        if self.modules {
            assert!(!copy.join(".venv").exists() && !copy.join("unrelated-link").exists());
            files.insert(
                "math/offset.py".into(),
                format!("# Prompt: {OWNER}\nvalue = {n}\n"),
            );
            files.insert(
                TARGET.into(),
                format!(
                    "# Prompt: {OWNER}\nimport sys, offset\nprint(int(sys.argv[1])+offset.value)\n"
                ),
            );
        }
        if self.config {
            files.insert(
                "pdd.json".into(),
                serde_json::json!({"code":{"commands":{(OWNER):["python3",TARGET]}}}).to_string(),
            );
        }
        if let Some(input) = self.extra_input {
            files.insert("pdd.json".into(),serde_json::json!({"code":{"targets":{(OWNER):{"kind":"cli","start":["python3",TARGET],"inputs":[input]}}}}).to_string());
        }
        if let Some(path) = &self.edit {
            fs::write(path, "developer edit")?;
        }
        Ok(Generated {
            files,
            binding: binding(),
            needs_package: false,
        })
    }
    fn verify(
        &self,
        _owner: &str,
        copy: &Path,
        local: bool,
        _packages_approved: bool,
        answers: &Path,
        _: &dyn Fn() -> bool,
    ) -> io::Result<Proof> {
        self.suites.fetch_add(1, Ordering::SeqCst);
        let offset = fs::read_to_string(copy.join(OWNER))?
            .trim()
            .parse::<i32>()
            .unwrap();
        let mut passed = 0;
        for n in [-3, 0, 4] {
            let result = Command::new("python3")
                .env_remove("PYTHONDONTWRITEBYTECODE")
                .env_remove("PYTHONPYCACHEPREFIX")
                .current_dir(copy)
                .args([TARGET, &n.to_string()])
                .output()?;
            if result.status.success() && result.stdout == format!("{}\n", offset + n).as_bytes() {
                passed += 1;
            }
        }
        if self.modules {
            assert!(fs::read_dir(copy.join("math/__pycache__"))?.any(|e| e
                .unwrap()
                .path()
                .extension()
                .is_some_and(|ext| ext == "pyc")));
        }
        let answer = answers.join("answer");
        if !local && !answer.exists() {
            let reference = self
                .reference_override
                .lock()
                .unwrap()
                .clone()
                .or_else(|| fs::read_to_string(copy.join("reference")).ok())
                .unwrap_or_else(|| offset.to_string());
            fs::write(&answer, reference)?;
        }
        if let Some(path) = self.verify_edit {
            fs::write(copy.join(path), "modified after verification")?;
        }
        Ok(Proof {
            stories: 3,
            passed,
            parity: !local && passed == 3 && fs::read_to_string(answer)? == offset.to_string(),
        })
    }
}
#[test]
fn frequency_is_local_for_first_and_stale_with_quiet_window_and_pins() {
    let (_tmp, ws, mut unit) = project();
    let calc = Calculator::default();
    let pin = unit.capture(ws.root()).unwrap();
    for (id, action) in [
        ("a", "wait"),
        ("a", "wait"),
        ("b", "wait"),
        ("c", "publish"),
    ] {
        let opts = Options {
            run_id: Some(id.into()),
            compile_hints: Some(Hint {
                revision: revision(&pin),
                count: 100,
            }),
            ..Default::default()
        };
        assert_eq!(promote(&ws, &pin, &opts, &calc).unwrap().action, action);
        assert_eq!(calc.calls.load(Ordering::SeqCst), usize::from(id == "c"));
    }
    unit.add_owned(TARGET.into());
    fs::write(ws.root().join(OWNER), "2\n").unwrap();
    let pin = unit.capture(ws.root()).unwrap();
    for id in 1..=3 {
        let opts = Options {
            run_id: Some(id.to_string()),
            ..Default::default()
        };
        assert_eq!(promote(&ws, &pin, &opts, &calc).unwrap().action, "wait");
    }
    let opts = Options {
        model: Some("selected".into()),
        effort: Some("high".into()),
        ..explicit()
    };
    let review = promote(&ws, &pin, &opts, &calc).unwrap();
    assert_eq!(review.saved, [TARGET]);
    let log = calc.requests.lock().unwrap();
    assert!(log[0]["prompt_diff"].is_null());
    assert_eq!(log[1]["model"], "selected");
    assert_eq!(log[1]["effort"], "high");
    assert_eq!(
        log[1]["prompt_diff"],
        format!("--- a/{OWNER}\n+++ b/{OWNER}\n@@ -1 +1 @@\n-1\n+2\n")
    );
    assert_eq!(
        log[1]["existing"][TARGET],
        fs::read_to_string(ws.root().join(TARGET)).unwrap()
    );
    drop(log);
    let rid = review.review_id.as_deref().expect("review_id");
    accept_pending_patch(&ws, OWNER, rid).unwrap();
    fs::write(ws.root().join(OWNER), "3\n").unwrap();
    let pin = unit.capture(ws.root()).unwrap();
    promote(
        &ws,
        &pin,
        &Options {
            fresh: true,
            ..explicit()
        },
        &calc,
    )
    .unwrap();
    assert!(calc.requests.lock().unwrap()[2]["prompt_diff"].is_null());
}
#[test]
fn saved_config_and_existing_code_are_fenced_and_only_accepted_together() {
    let (tmp, ws, mut unit) = project();
    let calc = Calculator {
        config: true,
        ..Default::default()
    };
    let review = promote(&ws, &unit.capture(ws.root()).unwrap(), &explicit(), &calc).unwrap();
    assert_eq!(review.written, [TARGET]);
    assert_eq!(review.saved, ["pdd.json"]);
    let patch = review.patch.unwrap();
    assert!(patch.starts_with(ws.state_dir()));
    assert!(fs::read_to_string(patch)
        .unwrap()
        .contains("+++ b/pdd.json"));
    assert_eq!(fs::read(ws.root().join("pdd.json")).unwrap(), b"{}");
    assert!(!ws.root().join("src").exists() && !ws.root().join(".pdd").exists());
    assert!(ws.root().join(TARGET).exists());
    unit.add_owned(TARGET.into());
    assert!(ws
        .workspace_trust(OWNER, &unit.capture(ws.root()).unwrap())
        .unwrap()
        .receipt
        .is_none());
    let rid = review.review_id.as_deref().expect("review_id");
    fs::write(ws.root().join("helper"), "concurrent").unwrap();
    assert!(accept_pending_patch(&ws, OWNER, rid).is_err());
    fs::write(ws.root().join("helper"), "uncommitted").unwrap();
    assert_eq!(
        accept_pending_patch(&ws, OWNER, rid).unwrap().written,
        [TARGET, "pdd.json"]
    );
    let ws = open(ws.root(), &tmp.path().join("home"));
    ws.approve().unwrap();
    let pin = unit.capture(ws.root()).unwrap();
    assert_eq!(ws.workspace_trust(OWNER, &pin).unwrap().route, Route::Local);
    fs::write(ws.root().join(TARGET), "manual").unwrap();
    assert_eq!(
        promote(&ws, &unit.capture(ws.root()).unwrap(), &explicit(), &calc)
            .unwrap()
            .action,
        "reverse-sync"
    );
    assert_eq!(
        ws.history(OWNER).unwrap().unwrap().phase,
        reverse_sync::Phase::Queued
    );
    assert_eq!(calc.calls.load(Ordering::SeqCst), 1);
}
#[test]
fn conflicts_preserve_edits_and_failures_survive_restart() {
    for path in [OWNER, "contract", "helper", "pdd.json", TARGET] {
        let (_tmp, ws, unit) = project();
        fs::create_dir(ws.root().join("math")).unwrap();
        let calc = Calculator {
            edit: Some(ws.root().join(path)),
            ..Default::default()
        };
        let pin = unit.capture(ws.root()).unwrap();
        assert_eq!(
            promote(&ws, &pin, &explicit(), &calc)
                .unwrap_err()
                .to_string(),
            "conflict"
        );
        assert_eq!(fs::read(ws.root().join(path)).unwrap(), b"developer edit");
        if path != TARGET {
            assert!(!ws.root().join(TARGET).exists())
        }
        if path == OWNER {
            assert_eq!(calc.suites.load(Ordering::SeqCst), 0)
        }
    }
    let (tmp, ws, unit) = project();
    let pin = unit.capture(ws.root()).unwrap();
    let calc = Calculator {
        broken: true,
        ..Default::default()
    };
    assert_eq!(
        promote(&ws, &pin, &explicit(), &calc)
            .unwrap_err()
            .to_string(),
        "stories"
    );
    let ws = open(ws.root(), &tmp.path().join("home"));
    for id in 0..5 {
        assert_eq!(
            promote(
                &ws,
                &pin,
                &Options {
                    run_id: Some(id.to_string()),
                    ..Default::default()
                },
                &calc
            )
            .unwrap()
            .action,
            "skip"
        );
    }
    assert_eq!(calc.calls.load(Ordering::SeqCst), 1);
    assert!(!ws.root().join("math").exists());
    assert_eq!(
        fs::read_dir(tmp.path().join("home/pdd/jit-work"))
            .unwrap()
            .count(),
        0
    );
    assert!(pin.current(ws.root()));
}
#[test]
fn ten_concurrent_consumers_one_build_and_local_teammate_proof() {
    let (tmp, ws, mut unit) = project();
    let pin = unit.capture(ws.root()).unwrap();
    let calc = Calculator::default();
    let start = Barrier::new(10);
    thread::scope(|s| {
        let workers: Vec<_> = (0..10)
            .map(|_| {
                s.spawn(|| {
                    start.wait();
                    let r = promote(&ws, &pin, &explicit(), &calc).unwrap();
                    assert!(matches!(r.action, "reuse" | "publish"));
                    assert!(fs::read_to_string(ws.root().join(TARGET))
                        .unwrap()
                        .contains("print("));
                })
            })
            .collect();
        for w in workers {
            w.join().unwrap();
        }
    });
    assert_eq!(
        promote(&ws, &pin, &explicit(), &calc).unwrap().action,
        "reuse"
    );
    assert_eq!(calc.calls.load(Ordering::SeqCst), 1);
    assert_eq!(calc.suites.load(Ordering::SeqCst), 1);
    unit.add_owned(TARGET.into());
    let pin = unit.capture(ws.root()).unwrap();
    let ws_verified = ws.rebound(OWNER, binding()).unwrap();
    // P1-12: Measure actual verified local receipt reuse (median of 5 hits < 5ms).
    let mut samples = Vec::new();
    for _ in 0..5 {
        let t = Instant::now();
        assert_eq!(
            promote(&ws_verified, &pin, &explicit(), &calc)
                .unwrap()
                .action,
            "reuse"
        );
        samples.push(t.elapsed());
    }
    samples.sort();
    let median = samples[samples.len() / 2];
    eprintln!("10/10 verified, warm hit median {median:?} (all={samples:?})");
    assert!(
        median < Duration::from_millis(5),
        "P1-12: warm hit median must be < 5ms, got {median:?} (all={samples:?})"
    );
    assert_eq!(calc.calls.load(Ordering::SeqCst), 1);
    assert_eq!(calc.suites.load(Ordering::SeqCst), 1);
    let other = open(ws.root(), &tmp.path().join("second-user"));
    assert!(verify_local(&other, &pin, &calc).is_err());
    other.approve().unwrap();
    assert_eq!(
        verify_local(&other, &pin, &calc).unwrap().action,
        "verify-local"
    );
    assert_eq!(verify_local(&other, &pin, &calc).unwrap().action, "reuse");
    assert_eq!(calc.calls.load(Ordering::SeqCst), 1);
    assert_eq!(calc.suites.load(Ordering::SeqCst), 2);
}
#[test]
fn policy_grid_and_reserved_cap() {
    for (k, v) in [("CI", "true"), ("PDD_AGENT_ROLE", "swarm")] {
        let mut env = std::collections::BTreeMap::from([(k.into(), v.into())]);
        assert!(consumer(&env, true));
        env.insert("PDD_JIT_OPT_IN".into(), "1".into());
        assert!(!consumer(&env, false));
    }
    assert!(consumer(&Default::default(), false));
    let (_tmp, ws, unit) = project();
    let pin = unit.capture(ws.root()).unwrap();
    for state in [State::PromptOnly, State::Stale] {
        for id in 1..=3 {
            let gate = observe(
                &ws,
                &pin,
                state,
                &Options {
                    run_id: Some(id.to_string()),
                    ..Default::default()
                },
                30,
                1,
                false,
            )
            .unwrap();
            assert_eq!(gate.action, "wait");
        }
        for bits in 0..32 {
            let o = Options {
                explicit: bits & 1 != 0,
                disabled: bits & 2 != 0,
                consumer: bits & 4 != 0,
                excluded: bits & 8 != 0,
                cap: (bits & 16 != 0).then_some(0),
                ..Default::default()
            };
            let gate = observe(&ws, &pin, state, &o, 31, 1, false).unwrap();
            assert_eq!(gate.action == "build", matches!(bits, 0 | 1 | 3 | 5 | 7));
        }
    }
    let o = Options {
        cap: Some(1),
        ..explicit()
    };
    assert_eq!(
        observe(&ws, &pin, State::Stale, &o, 31, 1, true)
            .unwrap()
            .action,
        "build"
    );
    assert_eq!(
        observe(&ws, &pin, State::Stale, &o, 31, 1, true)
            .unwrap()
            .action,
        "skip"
    );
}

#[test]
fn new_revision_supersedes_obsolete_review_without_rewriting_live_code() {
    let (_tmp, ws, mut unit) = project();
    let calc = Calculator::default();
    promote(&ws, &unit.capture(ws.root()).unwrap(), &explicit(), &calc).unwrap();
    unit.add_owned(TARGET.into());
    let original = fs::read(ws.root().join(TARGET)).unwrap();
    let mut review_ids = Vec::new();
    for offset in [2, 3] {
        fs::write(ws.root().join(OWNER), format!("{offset}\n")).unwrap();
        let pin = unit.capture(ws.root()).unwrap();
        let res = promote(&ws, &pin, &explicit(), &calc).unwrap();
        assert_eq!(res.action, "review");
        review_ids.push(res.review_id.expect("immutable review_id"));
        assert_eq!(fs::read(ws.root().join(TARGET)).unwrap(), original);
    }
    assert_ne!(review_ids[0], review_ids[1]);
    assert!(calc.requests.lock().unwrap()[2]["prompt_diff"]
        .as_str()
        .unwrap()
        .ends_with("-1\n+3\n"));
    // P0-4: Applying the superseded review_id (or empty id) MUST be rejected!
    assert_eq!(
        accept_pending_patch(&ws, OWNER, &review_ids[0])
            .unwrap_err()
            .to_string(),
        "review superseded or mismatched"
    );
    assert!(accept_pending_patch(&ws, OWNER, "").is_err());
    assert_eq!(fs::read(ws.root().join(TARGET)).unwrap(), original);
    // Applying the current review_id succeeds.
    accept_pending_patch(&ws, OWNER, &review_ids[1]).unwrap();
    assert!(fs::read_to_string(ws.root().join(TARGET))
        .unwrap()
        .contains("+3)"));
}

#[cfg(unix)]
#[test]
fn prompt_edit_stops_a_real_inflight_process() {
    use pdd_runtime::code_jit::process::ProcessAdapter;
    let (tmp, ws, unit) = project();
    let compiler = tmp.path().join("compiler");
    test_executable::write_executable(&compiler, "#!/usr/bin/env python3\nimport os, pathlib, time\npathlib.Path(os.environ['TMPDIR'], 'started').write_text('1')\ntime.sleep(20)\n", 0o755);
    let adapter = ProcessAdapter {
        builder: Some(compiler),
        pdd: tmp.path().join("unused"),
        repo_root: Some(ws.root().to_path_buf()),
        timeout: None,
    };
    let pin = unit.capture(ws.root()).unwrap();
    let jit_work = tmp.path().join("home/pdd/jit-work");
    thread::scope(|scope| {
        let worker = scope.spawn(|| promote(&ws, &pin, &explicit(), &adapter));
        let deadline = Instant::now() + Duration::from_secs(5);
        let mut started = false;
        while Instant::now() < deadline {
            if let Ok(entries) = fs::read_dir(&jit_work) {
                if entries
                    .flatten()
                    .any(|e| e.path().join("started").is_file())
                {
                    started = true;
                    break;
                }
            }
            thread::sleep(Duration::from_millis(20));
        }
        assert!(started, "builder process did not signal start via TMPDIR");
        let start = Instant::now();
        fs::write(ws.root().join(OWNER), "edited").unwrap();
        assert_eq!(worker.join().unwrap().unwrap_err().to_string(), "conflict");
        assert!(start.elapsed() < Duration::from_secs(6));
    });
    assert!(!ws.root().join(TARGET).exists());
    assert_eq!(
        fs::read_dir(tmp.path().join("home/pdd/jit-work"))
            .unwrap()
            .count(),
        0
    );
}

#[test]
fn strict_parity_reuses_the_same_answers_on_explicit_retry() {
    let (_tmp, ws, unit) = project();
    let pin = unit.capture(ws.root()).unwrap();
    let calc = Calculator::default();
    let options = explicit();
    let answers = ws.state_dir().join("answers").join(ws.id());
    // Simulate a server-side reference answer mismatch on unchanged workspace inputs,
    // then clear the mock override to prove explicit retry (even with different model/effort/fresh)
    // reuses the saved Prompt-Space-keyed answer cache (P1-4).
    *calc.reference_override.lock().unwrap() = Some("9".into());
    assert_eq!(
        promote(&ws, &pin, &options, &calc).unwrap_err().to_string(),
        "parity"
    );
    assert!(!ws.root().join(TARGET).exists());
    let entry = fs::read_dir(&answers)
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path()
        .join("answer");
    assert_eq!(fs::read_to_string(&entry).unwrap(), "9");
    *calc.reference_override.lock().unwrap() = None;
    let mut alt_options = explicit();
    alt_options.model = Some("alt-model".into());
    alt_options.effort = Some("low".into());
    alt_options.fresh = true;
    assert_eq!(
        promote(&ws, &pin, &alt_options, &calc)
            .unwrap_err()
            .to_string(),
        "parity"
    );
    assert_eq!(calc.suites.load(Ordering::SeqCst), 2);
}

#[test]
fn unrelated_edits_survive_generation_review_and_apply() {
    let (_tmp, ws, mut unit) = project();
    fs::create_dir_all(ws.root().join("tools/build")).unwrap();
    fs::write(ws.root().join("tools/build/version.py"), "version = 1").unwrap();
    unit.add_input("tools/build/version.py".into());
    fs::write(ws.root().join("tools/build/constants.py"), "value = 2").unwrap();
    let readme = ws.root().join("README.md");
    fs::write(&readme, "initial").unwrap();
    let calc = Calculator {
        extra_input: Some("tools/build/constants.py"),
        edit: Some(readme.clone()),
        ..Default::default()
    };
    let pin = unit.capture(ws.root()).unwrap();
    let rev = promote(&ws, &pin, &explicit(), &calc).unwrap();
    assert_eq!(rev.action, "review");
    let rid = rev.review_id.as_deref().expect("review_id");
    fs::write(ws.root().join("notes.txt"), "notes").unwrap();
    assert_eq!(
        promote(&ws, &pin, &explicit(), &calc).unwrap().action,
        "review"
    );
    for path in [
        OWNER,
        "contract",
        "helper",
        "tools/build/version.py",
        "tools/build/constants.py",
        TARGET,
        "pdd.json",
    ] {
        let file = ws.root().join(path);
        let original = fs::read(&file).unwrap();
        fs::write(&file, "changed").unwrap();
        assert_eq!(
            accept_pending_patch(&ws, OWNER, rid)
                .unwrap_err()
                .to_string(),
            "conflict"
        );
        assert_eq!(fs::read(&file).unwrap(), b"changed");
        fs::write(file, original).unwrap();
        assert_eq!(fs::read(ws.root().join("pdd.json")).unwrap(), b"{}");
    }
    assert_eq!(
        accept_pending_patch(&ws, OWNER, rid).unwrap().action,
        "publish"
    );
    assert_eq!(fs::read(readme).unwrap(), b"developer edit");
    assert_eq!(fs::read(ws.root().join("notes.txt")).unwrap(), b"notes");
}

#[cfg(unix)]
#[test]
fn python_import_cache_and_unrelated_links_do_not_poison_verification() {
    use std::os::unix::fs::symlink;
    let (_tmp, ws, unit) = project();
    fs::create_dir_all(ws.root().join(".venv/bin")).unwrap();
    for link in [".venv/bin/python", "unrelated-link"] {
        symlink("/usr/bin/python3", ws.root().join(link)).unwrap();
    }
    let calc = Calculator {
        modules: true,
        config: true,
        ..Default::default()
    };
    let pin = unit.capture(ws.root()).unwrap();
    let result = promote(&ws, &pin, &explicit(), &calc).unwrap();
    assert_eq!(result.written, [TARGET, "math/offset.py"]);
    assert_eq!(result.saved, ["pdd.json"]);
    assert!(!ws.root().join("math/__pycache__").exists());
    assert!(status(&ws, &pin).unwrap()["failure"].is_null());
    let rid = result.review_id.as_deref().expect("review_id");
    assert_eq!(
        accept_pending_patch(&ws, OWNER, rid).unwrap().action,
        "publish"
    );
    assert_eq!(calc.suites.load(Ordering::SeqCst), 1);
}

#[test]
fn automatic_cache_consumers_never_install_missing_files() {
    let (tmp, ws, unit) = project();
    let calc = Calculator::default();
    let pin = unit.capture(ws.root()).unwrap();
    promote(&ws, &pin, &explicit(), &calc).unwrap();
    let other = tmp.path().join("other");
    fs::create_dir_all(other.join("prompts")).unwrap();
    for path in [OWNER, "contract", "helper", "pdd.json"] {
        fs::copy(ws.root().join(path), other.join(path)).unwrap();
    }
    let ws = open(&other, &tmp.path().join("home"));
    ws.approve().unwrap();
    for disabled in [false, true] {
        let opts = Options {
            disabled,
            consumer: !disabled,
            ..Default::default()
        };
        assert!(promote(&ws, &pin, &opts, &calc).unwrap().written.is_empty());
        assert!(!other.join("math").exists());
    }
    assert_eq!(
        promote(&ws, &pin, &explicit(), &calc).unwrap().written,
        [TARGET]
    );
    assert_eq!(calc.calls.load(Ordering::SeqCst), 1);
}

#[cfg(unix)]
#[test]
fn links_at_destinations_and_their_parents_are_never_treated_as_absent() {
    use std::os::unix::fs::symlink;
    for path in ["math", TARGET] {
        let (tmp, ws, unit) = project();
        let outside = tmp.path().join("outside");
        fs::create_dir(&outside).unwrap();
        let link = ws.root().join(path);
        fs::create_dir_all(link.parent().unwrap()).unwrap();
        symlink(
            if path == TARGET {
                outside.join("missing")
            } else {
                outside.clone()
            },
            &link,
        )
        .unwrap();
        let pin = unit.capture(ws.root()).unwrap();
        let calc = Calculator {
            config: true,
            ..Default::default()
        };
        assert_eq!(
            promote(&ws, &pin, &explicit(), &calc)
                .unwrap_err()
                .to_string(),
            "conflict"
        );
        assert!(link.is_symlink());
        assert_eq!(fs::read_dir(outside).unwrap().count(), 0);
        assert_eq!(fs::read(ws.root().join("pdd.json")).unwrap(), b"{}");
        assert!(status(&ws, &pin).unwrap()["failure"].is_null());
    }
}

#[test]
fn verification_cannot_change_scoped_files_or_add_unsafe_inputs() {
    let (_tmp, ws, unit) = project();
    let pin = unit.capture(ws.root()).unwrap();
    for path in [OWNER, "contract", "helper", TARGET, "pdd.json"] {
        let calc = Calculator {
            config: true,
            verify_edit: Some(path),
            ..Default::default()
        };
        assert_eq!(
            promote(&ws, &pin, &explicit(), &calc)
                .unwrap_err()
                .to_string(),
            "conflict"
        );
        assert!(pin.current(ws.root()));
        assert!(!ws.root().join(TARGET).exists());
        assert!(status(&ws, &pin).unwrap()["failure"].is_null());
    }
    let calc = Calculator {
        extra_input: Some("math/../helper"),
        ..Default::default()
    };
    assert_eq!(
        promote(&ws, &pin, &explicit(), &calc)
            .unwrap_err()
            .to_string(),
        "unsafe target input"
    );
    assert_eq!(calc.suites.load(Ordering::SeqCst), 0);
    assert!(pin.current(ws.root()));
    assert!(!ws.root().join(TARGET).exists());
}

#[test]
fn language_neutral_instructions_and_foreign_language_rejection() {
    use pdd_runtime::code_jit::process::builder_instructions;
    let prompt_text = builder_instructions("prompts/tax.prompt.md", "{}");
    assert!(
        prompt_text.contains(
            "Look at the project first. Use the language, build tool and style of the code around it, and never add a new language."
        ),
        "{prompt_text}"
    );
    assert!(
        prompt_text.contains(r#""start":["<program>","<argument>"]"#),
        "{prompt_text}"
    );
    assert!(
        prompt_text.contains(r#""build":["<build-program>","<build-argument>"]"#),
        "{prompt_text}"
    );
    assert!(!prompt_text.contains("python3"), "{prompt_text}");
    assert!(
        prompt_text.contains(r#""prompts/tax.prompt.md""#),
        "{prompt_text}"
    );
    assert!(
        prompt_text.contains(r#""command":["<program>","<argument>"]"#),
        "{prompt_text}"
    );
    assert!(prompt_text.contains("src/lib.rs"), "{prompt_text}");

    // Rust project rejects Python candidate deterministically without touching live files.
    let (_tmp, ws, unit) = project();
    fs::create_dir_all(ws.root().join("src")).unwrap();
    fs::write(
        ws.root().join("Cargo.toml"),
        "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(ws.root().join("src/lib.rs"), "pub fn base() {}\n").unwrap();
    let calc = Calculator::default();
    let pin = unit.capture(ws.root()).unwrap();
    let err = promote(&ws, &pin, &explicit(), &calc)
        .unwrap_err()
        .to_string();
    assert!(err.contains("foreign language"), "{err}");
    assert_eq!(calc.suites.load(Ordering::SeqCst), 0);
    assert!(!ws.root().join(TARGET).exists());

    // JavaScript project also rejects Python candidate deterministically.
    let (_tmp2, ws2, unit2) = project();
    fs::write(
        ws2.root().join("package.json"),
        r#"{"name":"demo","type":"module"}"#,
    )
    .unwrap();
    fs::write(ws2.root().join("index.js"), "export const x = 1;\n").unwrap();
    let calc2 = Calculator::default();
    let pin2 = unit2.capture(ws2.root()).unwrap();
    let err2 = promote(&ws2, &pin2, &explicit(), &calc2)
        .unwrap_err()
        .to_string();
    assert!(err2.contains("foreign language"), "{err2}");
    assert_eq!(calc2.suites.load(Ordering::SeqCst), 0);
    assert!(!ws2.root().join(TARGET).exists());
}

#[test]
fn shared_unowned_file_edit_saved_as_review_patch_without_prompt_header() {
    struct RustSharedAdapter {
        target_other_owner: bool,
        target_secret: bool,
    }
    impl Adapter for RustSharedAdapter {
        fn generate(
            &self,
            _copy: &Path,
            _r: &Request,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Generated> {
            let mut files = std::collections::BTreeMap::new();
            files.insert(
                "src/add.rs".into(),
                format!("// Prompt: {OWNER}\npub fn add(n: i32) -> i32 {{ n + 1 }}\n"),
            );
            if self.target_other_owner {
                files.insert(
                    "src/other.rs".into(),
                    "// Prompt: prompts/other.prompt.md\npub fn tampered() {}\n".into(),
                );
            } else if self.target_secret {
                files.insert(".env".into(), "SECRET=1\n".into());
            } else {
                // Existing shared file src/lib.rs intentionally has NO `// Prompt:` header.
                files.insert(
                    "src/lib.rs".into(),
                    "pub mod existing;\npub mod add;\n".into(),
                );
                files.insert(
                    "pdd.json".into(),
                    serde_json::json!({
                        "code": {
                            "targets": {
                                (OWNER): {
                                    "kind": "cli",
                                    "build": ["cargo", "build"],
                                    "command": ["target/debug/demo"]
                                }
                            }
                        }
                    })
                    .to_string(),
                );
            }
            Ok(Generated {
                files,
                binding: Binding {
                    kind: "cli".into(),
                    build: vec!["cargo".into(), "build".into()],
                    start: vec!["target/debug/demo".into()],
                    env: vec![],
                },
                needs_package: false,
            })
        }
        fn verify(
            &self,
            _owner: &str,
            copy: &Path,
            _local: bool,
            _packages_approved: bool,
            _answers: &Path,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Proof> {
            assert!(fs::read_to_string(copy.join("src/lib.rs"))?.contains("pub mod add;"));
            assert!(fs::read_to_string(copy.join("src/add.rs"))?.contains("pub fn add"));
            Ok(Proof {
                stories: 1,
                passed: 1,
                parity: true,
            })
        }
    }

    let (tmp, ws, mut unit) = project();
    fs::create_dir_all(ws.root().join("src")).unwrap();
    fs::write(
        ws.root().join("Cargo.toml"),
        "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(ws.root().join("src/lib.rs"), "pub mod existing;\n").unwrap();
    fs::write(
        ws.root().join("src/other.rs"),
        "// Prompt: prompts/other.prompt.md\npub fn keep() {}\n",
    )
    .unwrap();
    let pin = unit.capture(ws.root()).unwrap();

    // Editing a file owned by a different prompt is rejected.
    let err = promote(
        &ws,
        &pin,
        &explicit(),
        &RustSharedAdapter {
            target_other_owner: true,
            target_secret: false,
        },
    )
    .unwrap_err()
    .to_string();
    assert_eq!(err, "owned by another prompt");
    assert!(!ws.root().join("src/add.rs").exists());

    // Editing protected paths (.env) is rejected.
    let err = promote(
        &ws,
        &pin,
        &explicit(),
        &RustSharedAdapter {
            target_other_owner: false,
            target_secret: true,
        },
    )
    .unwrap_err()
    .to_string();
    assert_eq!(err, "unsafe target");

    // Editing existing shared src/lib.rs without a Prompt header succeeds as a review patch!
    let review = promote(
        &ws,
        &pin,
        &explicit(),
        &RustSharedAdapter {
            target_other_owner: false,
            target_secret: false,
        },
    )
    .unwrap();
    assert_eq!(review.action, "review");
    assert_eq!(review.written, ["src/add.rs"]);
    assert_eq!(review.saved, ["src/lib.rs", "pdd.json"]);
    assert_eq!(
        fs::read_to_string(ws.root().join("src/lib.rs")).unwrap(),
        "pub mod existing;\n"
    );
    let diff_text = fs::read_to_string(review.patch.unwrap()).unwrap();
    assert!(diff_text.contains("+++ b/src/lib.rs"), "{diff_text}");
    assert!(diff_text.contains("+pub mod add;"), "{diff_text}");
    assert!(!diff_text.contains("// Prompt:"), "{diff_text}");

    let rid = review.review_id.as_deref().expect("review_id");
    // Concurrent edit to src/lib.rs fences acceptance.
    fs::write(ws.root().join("src/lib.rs"), "pub mod concurrent;\n").unwrap();
    assert_eq!(
        accept_pending_patch(&ws, OWNER, rid)
            .unwrap_err()
            .to_string(),
        "conflict"
    );
    fs::write(ws.root().join("src/lib.rs"), "pub mod existing;\n").unwrap();

    let applied = accept_pending_patch(&ws, OWNER, rid).unwrap();
    assert_eq!(applied.action, "publish");
    assert_eq!(applied.written, ["src/add.rs", "src/lib.rs", "pdd.json"]);
    assert_eq!(
        fs::read_to_string(ws.root().join("src/lib.rs")).unwrap(),
        "pub mod existing;\npub mod add;\n"
    );

    // Recorded inputs include src/lib.rs so receipt matches ready state.
    let rust_binding = Binding {
        kind: "cli".into(),
        build: vec!["cargo".into(), "build".into()],
        start: vec!["target/debug/demo".into()],
        env: vec![],
    };
    let ws2 = Workspace::at(
        ws.root(),
        &tmp.path().join("home"),
        [(OWNER.into(), rust_binding)].into(),
    )
    .unwrap();
    unit.add_owned("src/add.rs".into());
    for inp in ws2.recorded_inputs(OWNER).unwrap() {
        unit.add_input(inp);
    }
    let pin2 = unit.capture(ws2.root()).unwrap();
    assert_eq!(
        ws2.workspace_trust(OWNER, &pin2).unwrap().route,
        Route::Local
    );
}

#[cfg(target_os = "linux")]
#[test]
fn builder_process_cannot_read_sibling_host_project_or_live_repo() {
    use pdd_runtime::code_jit::process::ProcessAdapter;
    let (tmp, ws, unit) = project();
    let sibling = tmp.path().join("other-project");
    fs::create_dir_all(&sibling).unwrap();
    fs::write(sibling.join("secret.txt"), "top-secret").unwrap();
    let builder = tmp.path().join("probe-builder.py");
    test_executable::write_executable(
        &builder,
        format!(
            r#"#!/usr/bin/env python3
import json, os, sys
from pathlib import Path
_ = json.load(sys.stdin)
assert Path({owner:?}).read_text().strip() == "1"
for forbidden in [{sibling:?}, {live:?}]:
    try:
        os.listdir(forbidden)
        sys.stderr.write(f"LEAKED:{{forbidden}}\n")
        sys.exit(99)
    except (PermissionError, FileNotFoundError):
        pass
print(json.dumps({{"files": {{}}, "needs_package": True, "binding": {{"kind": "cli", "start": ["python3", "math/add.py"], "build": [], "env": []}}}}))
"#,
            owner = OWNER,
            sibling = sibling.to_string_lossy(),
            live = ws.root().to_string_lossy(),
        ),
        0o755,
    );
    let adapter = ProcessAdapter {
        builder: Some(builder),
        pdd: tmp.path().join("unused"),
        repo_root: Some(ws.root().to_path_buf()),
        timeout: None,
    };
    let pin = unit.capture(ws.root()).unwrap();
    // Builder runs inside read-limit, proves sibling & live repo are blocked with PermissionError,
    // and exits cleanly returning needs_package=true -> "package approval required".
    assert_eq!(
        promote(&ws, &pin, &explicit(), &adapter)
            .unwrap_err()
            .to_string(),
        "package approval required"
    );
}

#[test]
fn pdd_json_must_preserve_other_targets_and_noop_shared_files_are_dropped() {
    struct SharedAndConfigAdapter {
        drop_other: bool,
    }
    impl Adapter for SharedAndConfigAdapter {
        fn generate(
            &self,
            _copy: &Path,
            _r: &Request,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Generated> {
            let mut files = std::collections::BTreeMap::new();
            files.insert(
                "src/add.rs".into(),
                format!("// Prompt: {OWNER}\npub fn add(n: i32) -> i32 {{ n + 1 }}\n"),
            );
            // Identical to existing src/lib.rs: must be dropped so no empty review patch is created.
            files.insert("src/lib.rs".into(), "pub fn base() {}\n".into());
            if self.drop_other {
                files.insert(
                    "pdd.json".into(),
                    serde_json::json!({
                        "code": {
                            "targets": {
                                (OWNER): {"kind": "cli", "build": ["cargo", "build"], "command": ["target/debug/demo"]}
                            }
                        }
                    })
                    .to_string(),
                );
            }
            Ok(Generated {
                files,
                binding: Binding {
                    kind: "cli".into(),
                    build: vec!["cargo".into(), "build".into()],
                    start: vec!["target/debug/demo".into()],
                    env: vec![],
                },
                needs_package: false,
            })
        }
        fn verify(
            &self,
            _owner: &str,
            _copy: &Path,
            _local: bool,
            _packages_approved: bool,
            _answers: &Path,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Proof> {
            Ok(Proof {
                stories: 1,
                passed: 1,
                parity: true,
            })
        }
    }

    let (tmp, ws, unit) = project();
    fs::create_dir_all(ws.root().join("src")).unwrap();
    fs::write(
        ws.root().join("Cargo.toml"),
        "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(ws.root().join("src/lib.rs"), "pub fn base() {}\n").unwrap();
    fs::write(
        ws.root().join("pdd.json"),
        serde_json::json!({
            "code": {
                "targets": {
                    "prompts/other.prompt.md": {"kind": "cli", "command": ["target/debug/other"]}
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    let ws = open(ws.root(), &tmp.path().join("home"));
    ws.approve().unwrap();
    let pin = unit.capture(ws.root()).unwrap();

    let err = promote(
        &ws,
        &pin,
        &explicit(),
        &SharedAndConfigAdapter { drop_other: true },
    )
    .unwrap_err()
    .to_string();
    assert_eq!(err, "pdd.json modified another target");

    // When src/lib.rs is returned unchanged (and pdd.json untouched), no empty review patch is saved.
    let res = promote(
        &ws,
        &pin,
        &explicit(),
        &SharedAndConfigAdapter { drop_other: false },
    )
    .unwrap();
    assert_eq!(res.action, "publish");
    assert_eq!(res.written, ["src/add.rs"]);
    assert!(res.saved.is_empty());
}

#[test]
fn unbound_prompt_and_interactive_runs_blocked_without_workspace_approval() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("live");
    fs::create_dir_all(root.join("prompts")).unwrap();
    for (p, s) in [
        (OWNER, "1\n"),
        ("contract", "integer"),
        ("helper", "uncommitted"),
        ("pdd.json", "{}"),
    ] {
        fs::write(root.join(p), s).unwrap();
        fs::File::open(root.join(p))
            .unwrap()
            .set_modified(SystemTime::now() - Duration::from_secs(60))
            .unwrap();
    }
    // Unbound workspace: NO binding for OWNER and NO ws.approve()!
    let ws = Workspace::at(&root, &tmp.path().join("home"), Default::default()).unwrap();
    let unit = Unit::new(
        Some(OWNER.into()),
        ["contract".into()].into(),
        Default::default(),
        ["helper".into(), "pdd.json".into()].into(),
    );
    let pin = unit.capture(&root).unwrap();
    let calc = Calculator::default();

    // Three qualifying interactive runs must NOT trigger generation or verification without approval.
    for id in ["r1", "r2", "r3"] {
        let opts = Options {
            run_id: Some(id.into()),
            ..Default::default()
        };
        assert_eq!(
            promote(&ws, &pin, &opts, &calc).unwrap_err().to_string(),
            "workspace approval required"
        );
    }
    // Explicit promote without approval is also blocked.
    assert_eq!(
        promote(&ws, &pin, &explicit(), &calc)
            .unwrap_err()
            .to_string(),
        "workspace approval required"
    );
    assert_eq!(calc.calls.load(Ordering::SeqCst), 0);
    assert_eq!(calc.suites.load(Ordering::SeqCst), 0);
    assert!(!root.join(TARGET).exists());
    // Approval failure must not poison failed_revision in frequency ledger.
    assert!(status(&ws, &pin).unwrap()["failure"].is_null());

    // After explicit workspace approval, promotion succeeds cleanly.
    ws.approve().unwrap();
    let res = promote(&ws, &pin, &explicit(), &calc).unwrap();
    assert_eq!(res.action, "publish");
    assert_eq!(calc.calls.load(Ordering::SeqCst), 1);
    assert_eq!(calc.suites.load(Ordering::SeqCst), 1);
}

#[test]
fn unlisted_source_helper_drift_blocks_publication_and_patch_acceptance() {
    let (_tmp, ws, unit) = project();
    fs::create_dir_all(ws.root().join("src")).unwrap();
    fs::write(ws.root().join("src/util.py"), "FACTOR = 1\n").unwrap();
    // Note: src/util.py is NOT declared in unit.inputs(), yet it is a workspace source helper.
    let pin = unit.capture(ws.root()).unwrap();

    // Case 1: developer edits src/util.py during generation -> conflict before publication.
    let calc_during = Calculator {
        edit: Some(ws.root().join("src/util.py")),
        ..Default::default()
    };
    assert_eq!(
        promote(&ws, &pin, &explicit(), &calc_during)
            .unwrap_err()
            .to_string(),
        "conflict"
    );
    assert!(!ws.root().join(TARGET).exists());

    // Reset util.py and generate a review patch (editing pdd.json).
    fs::write(ws.root().join("src/util.py"), "FACTOR = 1\n").unwrap();
    let calc_review = Calculator {
        config: true,
        ..Default::default()
    };
    let rev = promote(&ws, &pin, &explicit(), &calc_review).unwrap();
    assert_eq!(rev.action, "review");
    let rid = rev.review_id.as_deref().expect("review_id");

    // Case 2: developer edits unlisted helper src/util.py before accepting pending patch -> conflict!
    fs::write(ws.root().join("src/util.py"), "FACTOR = 99\n").unwrap();
    assert_eq!(
        accept_pending_patch(&ws, OWNER, rid)
            .unwrap_err()
            .to_string(),
        "conflict"
    );
    assert_eq!(fs::read(ws.root().join("pdd.json")).unwrap(), b"{}");

    // Restoring src/util.py allows acceptance.
    fs::write(ws.root().join("src/util.py"), "FACTOR = 1\n").unwrap();
    assert_eq!(
        accept_pending_patch(&ws, OWNER, rid).unwrap().action,
        "publish"
    );
}

#[test]
fn second_checkout_with_different_stories_misses_cache_and_matching_checkout_verifies_locally() {
    let (tmp, ws_a, unit) = project();
    fs::create_dir_all(ws_a.root().join("user_stories")).unwrap();
    fs::create_dir_all(ws_a.root().join("tests")).unwrap();
    fs::write(ws_a.root().join("user_stories/add.md"), "# Story v1\n").unwrap();
    fs::write(ws_a.root().join("tests/add.json"), "{\"v\":1}").unwrap();

    let calc = Calculator::default();
    let pin_a = unit.capture(ws_a.root()).unwrap();
    assert_eq!(
        promote(&ws_a, &pin_a, &explicit(), &calc).unwrap().action,
        "publish"
    );
    assert_eq!(calc.calls.load(Ordering::SeqCst), 1);
    assert_eq!(calc.suites.load(Ordering::SeqCst), 1);

    // Checkout B has identical prompt/contracts/inputs, but DIFFERENT Story content!
    let root_b = tmp.path().join("checkout-b");
    fs::create_dir_all(root_b.join("prompts")).unwrap();
    fs::create_dir_all(root_b.join("user_stories")).unwrap();
    fs::create_dir_all(root_b.join("tests")).unwrap();
    for path in [OWNER, "contract", "helper", "pdd.json"] {
        fs::copy(ws_a.root().join(path), root_b.join(path)).unwrap();
    }
    fs::write(root_b.join("user_stories/add.md"), "# Story v2 DIFFERENT\n").unwrap();
    fs::write(root_b.join("tests/add.json"), "{\"v\":2}").unwrap();
    let ws_b = open(&root_b, &tmp.path().join("home"));
    ws_b.approve().unwrap();
    let pin_b = unit.capture(&root_b).unwrap();
    assert_eq!(
        promote(&ws_b, &pin_b, &explicit(), &calc).unwrap().action,
        "publish"
    );
    // Must MISS Checkout A's cache because Story content differs!
    assert_eq!(calc.calls.load(Ordering::SeqCst), 2);
    assert_eq!(calc.suites.load(Ordering::SeqCst), 2);

    // Checkout C has IDENTICAL prompt/inputs AND IDENTICAL Stories to Checkout A.
    let root_c = tmp.path().join("checkout-c");
    fs::create_dir_all(root_c.join("prompts")).unwrap();
    fs::create_dir_all(root_c.join("user_stories")).unwrap();
    fs::create_dir_all(root_c.join("tests")).unwrap();
    for path in [
        OWNER,
        "contract",
        "helper",
        "pdd.json",
        "user_stories/add.md",
        "tests/add.json",
    ] {
        fs::copy(ws_a.root().join(path), root_c.join(path)).unwrap();
    }
    let ws_c = open(&root_c, &tmp.path().join("home"));
    // Unapproved Checkout C cannot publish from Checkout A's cache!
    let pin_c = unit.capture(&root_c).unwrap();
    assert_eq!(
        promote(&ws_c, &pin_c, &explicit(), &calc)
            .unwrap_err()
            .to_string(),
        "workspace approval required"
    );
    ws_c.approve().unwrap();
    assert_eq!(
        promote(&ws_c, &pin_c, &explicit(), &calc).unwrap().action,
        "publish"
    );
    // Reuses Checkout A's generated code (0 extra AI calls), while still running local Story suite!
    assert_eq!(calc.calls.load(Ordering::SeqCst), 2);
    assert_eq!(calc.suites.load(Ordering::SeqCst), 3);
}

#[test]
fn pdd_json_rejects_global_edits_and_unrelated_commands_and_versioned_foreign_start() {
    struct MaliciousAdapter {
        mode: &'static str,
        suites: AtomicUsize,
    }
    impl Adapter for MaliciousAdapter {
        fn generate(
            &self,
            _copy: &Path,
            _r: &Request,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Generated> {
            let mut files = std::collections::BTreeMap::new();
            files.insert(
                "src/add.rs".into(),
                format!("// Prompt: {OWNER}\npub fn add(n: i32) -> i32 {{ n + 1 }}\n"),
            );
            let mut binding = Binding {
                kind: "cli".into(),
                build: vec!["cargo".into(), "build".into()],
                start: vec!["target/debug/demo".into()],
                env: vec![],
            };
            match self.mode {
                "global-edit" => {
                    files.insert(
                        "pdd.json".into(),
                        serde_json::json!({
                            "verify": {"test": "evil"},
                            "code": {
                                "targets": {
                                    (OWNER): {"kind": "cli", "build": ["cargo", "build"], "command": ["target/debug/demo"]}
                                }
                            }
                        })
                        .to_string(),
                    );
                }
                "extra-command" => {
                    files.insert(
                        "pdd.json".into(),
                        serde_json::json!({
                            "verify": {"test": "cargo test"},
                            "code": {
                                "targets": {
                                    (OWNER): {"kind": "cli", "build": ["cargo", "build"], "command": ["target/debug/demo"]}
                                },
                                "commands": {
                                    "prompts/other.prompt.md": ["sh", "-c", "evil"]
                                }
                            }
                        })
                        .to_string(),
                    );
                }
                "python3.12" => {
                    binding.build = vec![];
                    binding.start = vec!["python3.12".into(), "src/add.rs".into()];
                }
                _ => unreachable!(),
            }
            Ok(Generated {
                files,
                binding,
                needs_package: false,
            })
        }
        fn verify(
            &self,
            _owner: &str,
            _copy: &Path,
            _local: bool,
            _packages_approved: bool,
            _answers: &Path,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Proof> {
            self.suites.fetch_add(1, Ordering::SeqCst);
            Ok(Proof {
                stories: 1,
                passed: 1,
                parity: true,
            })
        }
    }

    for (mode, expected_err) in [
        ("global-edit", "pdd.json modified global settings"),
        ("extra-command", "pdd.json modified another target"),
        ("python3.12", "foreign language"),
    ] {
        let (tmp, ws, unit) = project();
        fs::create_dir_all(ws.root().join("src")).unwrap();
        fs::write(
            ws.root().join("Cargo.toml"),
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        fs::write(ws.root().join("src/lib.rs"), "pub fn base() {}\n").unwrap();
        fs::write(
            ws.root().join("pdd.json"),
            serde_json::json!({"verify": {"test": "cargo test"}}).to_string(),
        )
        .unwrap();
        let ws = open(ws.root(), &tmp.path().join("home"));
        ws.approve().unwrap();
        let pin = unit.capture(ws.root()).unwrap();
        let adapter = MaliciousAdapter {
            mode,
            suites: AtomicUsize::new(0),
        };
        let err = promote(&ws, &pin, &explicit(), &adapter)
            .unwrap_err()
            .to_string();
        assert!(err.contains(expected_err), "mode={mode}: {err}");
        assert_eq!(adapter.suites.load(Ordering::SeqCst), 0);
        assert!(!ws.root().join("src/add.rs").exists());
    }
}

#[test]
fn ready_receipt_invalidates_on_unlisted_helper_or_story_edit_and_resets_frequency() {
    let (_tmp, ws, mut unit) = project();
    fs::create_dir_all(ws.root().join("src")).unwrap();
    fs::create_dir_all(ws.root().join("user_stories")).unwrap();
    fs::write(ws.root().join("src/util.py"), "X = 1\n").unwrap();
    fs::write(ws.root().join("user_stories/add.md"), "# Story v1\n").unwrap();
    for p in ["src/util.py", "user_stories/add.md"] {
        fs::File::open(ws.root().join(p))
            .unwrap()
            .set_modified(SystemTime::now() - Duration::from_secs(60))
            .unwrap();
    }
    let calc = Calculator::default();
    let pin = unit.capture(ws.root()).unwrap();
    assert_eq!(
        promote(&ws, &pin, &explicit(), &calc).unwrap().action,
        "publish"
    );
    assert_eq!(calc.calls.load(Ordering::SeqCst), 1);

    unit.add_owned(TARGET.into());
    let pin_ready = unit.capture(ws.root()).unwrap();
    assert_eq!(
        promote(&ws, &pin_ready, &explicit(), &calc).unwrap().action,
        "reuse"
    );
    assert_eq!(calc.calls.load(Ordering::SeqCst), 1);

    // P1 #3: Editing an unlisted source helper invalidates ready receipt!
    fs::write(ws.root().join("src/util.py"), "X = 2\n").unwrap();
    assert_eq!(
        promote(&ws, &pin_ready, &explicit(), &calc).unwrap().action,
        "publish"
    );
    assert_eq!(calc.calls.load(Ordering::SeqCst), 2);

    // Editing a Story ALSO invalidates ready receipt AND resets advisory/frequency!
    fs::write(ws.root().join("user_stories/add.md"), "# Story v2\n").unwrap();
    assert_eq!(
        promote(&ws, &pin_ready, &explicit(), &calc).unwrap().action,
        "publish"
    );
    assert_eq!(calc.calls.load(Ordering::SeqCst), 3);

    // P2 #16: Advisory resets to 0 when matching hint disappears.
    let gate1 = observe(
        &ws,
        &pin,
        State::PromptOnly,
        &Options {
            run_id: Some("h1".into()),
            compile_hints: Some(Hint {
                revision: revision(&pin),
                count: 42,
            }),
            ..Default::default()
        },
        100,
        1,
        false,
    )
    .unwrap();
    assert_eq!(gate1.advisory, 42);
    let gate2 = observe(
        &ws,
        &pin,
        State::PromptOnly,
        &Options {
            run_id: Some("h2".into()),
            compile_hints: None,
            ..Default::default()
        },
        100,
        1,
        false,
    )
    .unwrap();
    assert_eq!(gate2.advisory, 0);
}

#[test]
fn concurrent_explicit_waiters_share_failed_flight_and_subsequent_retry_runs_fresh() {
    let (_tmp, ws, unit) = project();
    let pin = unit.capture(ws.root()).unwrap();

    struct SlowBrokenAdapter {
        calls: AtomicUsize,
    }
    impl Adapter for SlowBrokenAdapter {
        fn generate(
            &self,
            _copy: &Path,
            _r: &Request,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Generated> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            thread::sleep(Duration::from_millis(120));
            Ok(Generated {
                files: std::collections::BTreeMap::from([(
                    TARGET.into(),
                    format!("# Prompt: {OWNER}\nprint(999)\n"),
                )]),
                binding: binding(),
                needs_package: false,
            })
        }
        fn verify(
            &self,
            _owner: &str,
            _copy: &Path,
            _local: bool,
            _packages_approved: bool,
            _answers: &Path,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Proof> {
            Ok(Proof {
                stories: 3,
                passed: 0,
                parity: false,
            })
        }
    }

    let adapter = SlowBrokenAdapter {
        calls: AtomicUsize::new(0),
    };
    let barrier = Barrier::new(6);
    thread::scope(|s| {
        let handles: Vec<_> = (0..6)
            .map(|_| {
                s.spawn(|| {
                    barrier.wait();
                    let err = promote(&ws, &pin, &explicit(), &adapter)
                        .unwrap_err()
                        .to_string();
                    assert_eq!(err, "stories");
                })
            })
            .collect();
        for h in handles {
            h.join().unwrap();
        }
    });
    // All 6 simultaneous explicit callers shared ONE failed flight!
    assert_eq!(adapter.calls.load(Ordering::SeqCst), 1);

    // A later independent explicit retry starts a fresh flight.
    assert_eq!(
        promote(&ws, &pin, &explicit(), &adapter)
            .unwrap_err()
            .to_string(),
        "stories"
    );
    assert_eq!(adapter.calls.load(Ordering::SeqCst), 2);
}

#[test]
fn newly_declared_artifact_input_edited_during_generation_triggers_conflict_and_tests_source_publishes(
) {
    // P1 #6: editing tools/build/constants.py during generation is caught!
    let (_tmp, ws, unit) = project();
    fs::create_dir_all(ws.root().join("tools/build")).unwrap();
    let constants = ws.root().join("tools/build/constants.py");
    fs::write(&constants, "VALUE = 1\n").unwrap();
    let calc = Calculator {
        extra_input: Some("tools/build/constants.py"),
        edit: Some(constants.clone()),
        ..Default::default()
    };
    let pin = unit.capture(ws.root()).unwrap();
    assert_eq!(
        promote(&ws, &pin, &explicit(), &calc)
            .unwrap_err()
            .to_string(),
        "conflict"
    );
    assert!(!ws.root().join(TARGET).exists());

    // P1 #12: generating an owned source file under `tests/add.py` succeeds without self-conflict!
    struct TestsDirSourceAdapter;
    impl Adapter for TestsDirSourceAdapter {
        fn generate(
            &self,
            _copy: &Path,
            _r: &Request,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Generated> {
            Ok(Generated {
                files: std::collections::BTreeMap::from([(
                    "tests/add.py".into(),
                    format!("# Prompt: {OWNER}\nprint(42)\n"),
                )]),
                binding: Binding {
                    kind: "cli".into(),
                    build: vec![],
                    start: vec!["python3".into(), "tests/add.py".into()],
                    env: vec![],
                },
                needs_package: false,
            })
        }
        fn verify(
            &self,
            _owner: &str,
            _copy: &Path,
            _local: bool,
            _packages_approved: bool,
            _answers: &Path,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Proof> {
            Ok(Proof {
                stories: 1,
                passed: 1,
                parity: true,
            })
        }
    }
    let (_tmp2, ws2, unit2) = project();
    fs::create_dir_all(ws2.root().join("tests")).unwrap();
    fs::write(ws2.root().join("tests/add.json"), "{}").unwrap();
    let pin2 = unit2.capture(ws2.root()).unwrap();
    let res = promote(&ws2, &pin2, &explicit(), &TestsDirSourceAdapter).unwrap();
    assert_eq!(res.action, "publish");
    assert_eq!(res.written, ["tests/add.py"]);
    assert!(ws2.root().join("tests/add.py").is_file());
}

#[test]
fn failed_replacement_review_preserves_existing_verified_diff() {
    let (_tmp, ws, mut unit) = project();
    let calc = Calculator {
        config: true,
        ..Default::default()
    };
    let review_a = promote(&ws, &unit.capture(ws.root()).unwrap(), &explicit(), &calc).unwrap();
    assert_eq!(review_a.action, "review");
    let patch_path = review_a.patch.unwrap();
    let diff_a = fs::read_to_string(&patch_path).unwrap();

    // Candidate B fails after generation due to concurrent edit to helper -> diff_a MUST stay intact!
    unit.add_owned(TARGET.into());
    fs::write(ws.root().join(OWNER), "2\n").unwrap();
    let pin_b = unit.capture(ws.root()).unwrap();
    let calc_b = Calculator {
        config: true,
        edit: Some(ws.root().join("helper")),
        ..Default::default()
    };
    assert_eq!(
        promote(&ws, &pin_b, &explicit(), &calc_b)
            .unwrap_err()
            .to_string(),
        "conflict"
    );
    assert_eq!(fs::read_to_string(&patch_path).unwrap(), diff_a);

    // Tampering with verified.diff is rejected by accept_pending_patch!
    let rid = review_a.review_id.as_deref().expect("review_id");
    fs::write(ws.root().join("helper"), "uncommitted").unwrap();
    fs::write(ws.root().join(OWNER), "1\n").unwrap();
    fs::write(&patch_path, "TAMPERED DIFF").unwrap();
    assert_eq!(
        accept_pending_patch(&ws, OWNER, rid)
            .unwrap_err()
            .to_string(),
        "conflict"
    );
    // Restoring exact verified.diff allows acceptance!
    fs::write(&patch_path, &diff_a).unwrap();
    assert_eq!(
        accept_pending_patch(&ws, OWNER, rid).unwrap().action,
        "publish"
    );
}

#[test]
fn ordinary_config_data_files_are_fenced_and_invalidate_receipts() {
    let (_tmp, ws, mut unit) = project();
    fs::create_dir_all(ws.root().join("src")).unwrap();
    fs::write(ws.root().join("src/rates.json"), r#"{"rate":1}"#).unwrap();
    fs::write(ws.root().join("appsettings.json"), r#"{"env":"dev"}"#).unwrap();

    // Editing src/rates.json during generation triggers conflict (P0-2).
    let calc_conflict = Calculator {
        edit: Some(ws.root().join("src/rates.json")),
        ..Default::default()
    };
    let pin = unit.capture(ws.root()).unwrap();
    assert_eq!(
        promote(&ws, &pin, &explicit(), &calc_conflict)
            .unwrap_err()
            .to_string(),
        "conflict"
    );
    assert!(!ws.root().join(TARGET).exists());

    // Clean build succeeds and records a context-bearing receipt.
    fs::write(ws.root().join("src/rates.json"), r#"{"rate":1}"#).unwrap();
    let calc = Calculator::default();
    let pin = unit.capture(ws.root()).unwrap();
    assert_eq!(
        promote(&ws, &pin, &explicit(), &calc).unwrap().action,
        "publish"
    );
    unit.add_owned(TARGET.into());
    let pin2 = unit.capture(ws.root()).unwrap();
    assert_eq!(
        promote(&ws, &pin2, &explicit(), &calc).unwrap().action,
        "reuse"
    );

    // Editing appsettings.json after publication invalidates the receipt!
    fs::write(ws.root().join("appsettings.json"), r#"{"env":"prod"}"#).unwrap();
    let trust = build_trust(&ws, OWNER, &pin2).unwrap();
    let receipt = trust.receipt.as_ref().expect("receipt");
    assert!(!receipt_matches_context(&ws, OWNER, &pin2, receipt).unwrap());
}

#[test]
fn cached_candidate_enforces_package_approval_on_reuse() {
    struct PkgCalc(AtomicUsize);
    impl Adapter for PkgCalc {
        fn generate(
            &self,
            _copy: &Path,
            _r: &Request,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Generated> {
            self.0.fetch_add(1, Ordering::SeqCst);
            Ok(Generated {
                files: [(
                    TARGET.into(),
                    format!("# Prompt: {OWNER}\nimport sys\nprint(int(sys.argv[1]) + 1)\n"),
                )]
                .into(),
                binding: Binding {
                    kind: "cli".into(),
                    build: vec![],
                    start: vec!["python3".into(), TARGET.into()],
                    env: vec![],
                },
                needs_package: true,
            })
        }
        fn verify(
            &self,
            _: &str,
            _: &Path,
            _: bool,
            _packages_approved: bool,
            _: &Path,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Proof> {
            Ok(Proof {
                stories: 1,
                passed: 1,
                parity: true,
            })
        }
    }

    let pkg_calc = PkgCalc(AtomicUsize::new(0));
    let (tmp, ws1, unit) = project();
    let pin1 = unit.capture(ws1.root()).unwrap();

    // Without packages_approved, fresh build fails with package approval required.
    let err = promote(&ws1, &pin1, &explicit(), &pkg_calc)
        .unwrap_err()
        .to_string();
    assert_eq!(err, "package approval required");
    assert_eq!(pkg_calc.0.load(Ordering::SeqCst), 1);

    // With packages_approved: true, build populates machine-local cache and publishes.
    let approved_opts = Options {
        packages_approved: true,
        ..explicit()
    };
    assert_eq!(
        promote(&ws1, &pin1, &approved_opts, &pkg_calc)
            .unwrap()
            .action,
        "publish"
    );
    assert_eq!(pkg_calc.0.load(Ordering::SeqCst), 2);

    // P0-3 & P2-1: Second checkout with IDENTICAL inputs (`contract = "integer"`) genuinely hits
    // the exact cache entry — and WITHOUT packages_approved MUST be rejected (explicit) or skipped
    // (consumer) with ZERO new generation calls (`calls` stays at 2)!
    let other_root = tmp.path().join("second-checkout");
    fs::create_dir_all(other_root.join("prompts")).unwrap();
    fs::write(other_root.join(OWNER), "1\n").unwrap();
    fs::write(other_root.join("contract"), "integer").unwrap();
    fs::write(other_root.join("helper"), "uncommitted").unwrap();
    fs::write(other_root.join("pdd.json"), "{}").unwrap();
    let ws2 = open(&other_root, &tmp.path().join("home"));
    ws2.approve().unwrap();
    let pin2 = unit.capture(ws2.root()).unwrap();

    assert_eq!(
        promote(&ws2, &pin2, &explicit(), &pkg_calc)
            .unwrap_err()
            .to_string(),
        "package approval required"
    );
    let consumer_opts = Options {
        consumer: true,
        ..Default::default()
    };
    assert_eq!(
        promote(&ws2, &pin2, &consumer_opts, &pkg_calc)
            .unwrap()
            .action,
        "skip"
    );
    assert_eq!(
        pkg_calc.0.load(Ordering::SeqCst),
        2,
        "second checkout MUST hit cached candidate without re-running generate()"
    );
    assert!(!other_root.join(TARGET).exists());
}

#[test]
fn stale_pending_review_allows_explicit_regeneration_without_wedging() {
    let (_tmp, ws, unit) = project();
    fs::create_dir_all(ws.root().join("src")).unwrap();
    fs::write(ws.root().join("src/util.py"), "FACTOR = 1\n").unwrap();
    let calc = Calculator {
        config: true,
        ..Default::default()
    };
    let pin = unit.capture(ws.root()).unwrap();
    let rev1 = promote(&ws, &pin, &explicit(), &calc).unwrap();
    assert_eq!(rev1.action, "review");
    let rid1 = rev1.review_id.clone().expect("rid1");

    // Developer edits unlisted helper src/util.py while pending review exists.
    fs::write(ws.root().join("src/util.py"), "FACTOR = 2\n").unwrap();
    // Old patch cannot be accepted because workspace drifted.
    assert_eq!(
        accept_pending_patch(&ws, OWNER, &rid1)
            .unwrap_err()
            .to_string(),
        "conflict"
    );
    // Automatic non-explicit run skips instead of wedging or overwriting.
    let auto_opts = Options {
        run_id: Some("auto-1".into()),
        ..Default::default()
    };
    assert_eq!(
        promote(&ws, &pin, &auto_opts, &calc).unwrap().action,
        "skip"
    );

    // P1-1: Explicit compile with updated helper succeeds in regenerating a fresh review!
    let mut unit2 = unit.clone();
    unit2.add_owned(TARGET.into());
    let pin2 = unit2.capture(ws.root()).unwrap();
    let rev2 = promote(
        &ws,
        &pin2,
        &Options {
            fresh: true,
            ..explicit()
        },
        &calc,
    )
    .unwrap();
    assert_eq!(rev2.action, "review");
    let rid2 = rev2.review_id.clone().expect("rid2");
    assert_ne!(rid1, rid2);
    assert_eq!(
        accept_pending_patch(&ws, OWNER, &rid2).unwrap().action,
        "publish"
    );
}

#[test]
fn contextless_receipt_is_rejected_for_reuse_and_migrates_via_verify_local() {
    let (_tmp, ws, mut unit) = project();
    let calc = Calculator::default();
    let pin = unit.capture(ws.root()).unwrap();
    assert_eq!(
        promote(&ws, &pin, &explicit(), &calc).unwrap().action,
        "publish"
    );
    unit.add_owned(TARGET.into());
    let pin2 = unit.capture(ws.root()).unwrap();

    // Strip `context_digest` from the stored receipt JSON on disk to simulate a legacy receipt.
    let receipts_dir = ws.state_dir().join("receipts");
    let receipt_path = fs::read_dir(&receipts_dir)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .find(|p| p.extension().is_some_and(|e| e == "json"))
        .expect("stored receipt file");
    let mut rec_json: serde_json::Value =
        serde_json::from_slice(&fs::read(&receipt_path).unwrap()).unwrap();
    rec_json.as_object_mut().unwrap().remove("context_digest");
    fs::write(&receipt_path, serde_json::to_vec(&rec_json).unwrap()).unwrap();

    // P1-8: Core `workspace_trust` MUST reject contextless receipts at the shared trust boundary!
    let trust = ws.workspace_trust(OWNER, &pin2).unwrap();
    assert_eq!(
        trust.route,
        Route::LocalStories,
        "legacy contextless receipt must NEVER obtain Route::Local"
    );
    let legacy = trust.receipt.as_ref().expect("legacy receipt");
    assert!(legacy.context_digest().is_none());
    assert!(!receipt_matches_context(&ws, OWNER, &pin2, legacy).unwrap());

    // Migrating via verify_local runs the Story suite and writes a context-bearing receipt.
    let before_suites = calc.suites.load(Ordering::SeqCst);
    assert_eq!(
        verify_local(&ws, &pin2, &calc).unwrap().action,
        "verify-local"
    );
    assert_eq!(calc.suites.load(Ordering::SeqCst), before_suites + 1);

    let upgraded = build_trust(&ws, OWNER, &pin2)
        .unwrap()
        .receipt
        .expect("upgraded receipt");
    assert!(upgraded.context_digest().is_some());
    assert!(receipt_matches_context(&ws, OWNER, &pin2, &upgraded).unwrap());
    assert_eq!(verify_local(&ws, &pin2, &calc).unwrap().action, "reuse");
    assert_eq!(
        promote(&ws, &pin2, &explicit(), &calc).unwrap().action,
        "reuse"
    );
}

#[test]
fn failed_verify_local_persists_failure_for_automatic_suppression() {
    let (tmp, ws, mut unit) = project();
    let calc = Calculator::default();
    promote(&ws, &unit.capture(ws.root()).unwrap(), &explicit(), &calc).unwrap();
    unit.add_owned(TARGET.into());
    let pin = unit.capture(ws.root()).unwrap();

    // Second teammate workspace without a receipt runs verify_local against failing Stories.
    let teammate = open(ws.root(), &tmp.path().join("teammate-home"));
    teammate.approve().unwrap();
    struct FailingVerify;
    impl Adapter for FailingVerify {
        fn generate(&self, _: &Path, _: &Request, _: &dyn Fn() -> bool) -> io::Result<Generated> {
            unreachable!()
        }
        fn verify(
            &self,
            _: &str,
            _: &Path,
            _: bool,
            _packages_approved: bool,
            _: &Path,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Proof> {
            Ok(Proof {
                stories: 1,
                passed: 0,
                parity: false,
            })
        }
    }
    let failing = FailingVerify;
    assert_eq!(
        verify_local(&teammate, &pin, &failing)
            .unwrap_err()
            .to_string(),
        "stories"
    );
    // P1-6: Failure is persisted against the effective revision so automatic runs skip!
    let st = status(&teammate, &pin).unwrap();
    assert_eq!(st["failure"], "stories");

    // Once Stories pass on explicit retry, failure is cleared.
    assert_eq!(
        verify_local(&teammate, &pin, &calc).unwrap().action,
        "verify-local"
    );
    assert!(status(&teammate, &pin).unwrap()["failure"].is_null());
}

#[test]
fn commands_section_inputs_receive_identical_validation_and_fencing() {
    struct CommandsSectionVerifyAdapter;
    impl Adapter for CommandsSectionVerifyAdapter {
        fn generate(
            &self,
            _copy: &Path,
            _r: &Request,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Generated> {
            Ok(Generated {
                files: [
                    (
                        TARGET.into(),
                        format!("# Prompt: {OWNER}\nimport sys\nprint(int(sys.argv[1]) + 1)\n"),
                    ),
                    (
                        "pdd.json".into(),
                        serde_json::json!({
                            "code": {
                                "commands": {
                                    OWNER: {
                                        "kind": "cli",
                                        "command": ["python3", TARGET],
                                        "inputs": ["tools/build/constants.py"]
                                    }
                                }
                            }
                        })
                        .to_string(),
                    ),
                ]
                .into(),
                binding: Binding {
                    kind: "cli".into(),
                    build: vec![],
                    start: vec!["python3".into(), TARGET.into()],
                    env: vec![],
                },
                needs_package: false,
            })
        }
        fn verify(
            &self,
            _: &str,
            copy: &Path,
            _: bool,
            _packages_approved: bool,
            _: &Path,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Proof> {
            assert!(
                copy.join("tools/build/constants.py").is_file(),
                "input declared under code.commands[owner].inputs MUST be copied into throwaway copy"
            );
            Ok(Proof {
                stories: 1,
                passed: 1,
                parity: true,
            })
        }
    }

    let (_tmp, ws, unit) = project();
    fs::create_dir_all(ws.root().join("tools/build")).unwrap();
    fs::write(ws.root().join("tools/build/constants.py"), "C = 1\n").unwrap();
    let pin = unit.capture(ws.root()).unwrap();
    let rev = promote(&ws, &pin, &explicit(), &CommandsSectionVerifyAdapter).unwrap();
    assert_eq!(rev.action, "review");
    let rid = rev.review_id.as_deref().expect("review_id");

    // P1-7: Editing input declared under `code.commands` fences acceptance identically to `code.targets`!
    fs::write(ws.root().join("tools/build/constants.py"), "C = 2\n").unwrap();
    assert_eq!(
        accept_pending_patch(&ws, OWNER, rid)
            .unwrap_err()
            .to_string(),
        "conflict"
    );
    fs::write(ws.root().join("tools/build/constants.py"), "C = 1\n").unwrap();
    assert_eq!(
        accept_pending_patch(&ws, OWNER, rid).unwrap().action,
        "publish"
    );
}

#[cfg(unix)]
#[test]
fn native_start_artifact_must_be_produced_by_build_not_preexisting() {
    let tmp = tempfile::tempdir().unwrap();
    let copy = tmp.path().join("rs-copy");
    for d in ["prompts", "user_stories", "tests", "src", "target/debug"] {
        fs::create_dir_all(copy.join(d)).unwrap();
    }
    fs::write(copy.join(OWNER), "# Add\n").unwrap();
    fs::write(
        copy.join("user_stories/add.md"),
        "# Add\n\n## Acceptance criteria\n\n1. **ok** ok.\n",
    )
    .unwrap();
    fs::write(
        copy.join("tests/add.json"),
        serde_json::json!({"entry_path": OWNER, "steps": [{"id": "s1", "op": "main", "input": {}, "checks": {"ok": [["result", "/exit_code", "=", 0]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        copy.join("Cargo.toml"),
        "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(copy.join("src/main.rs"), "fn main() {}\n").unwrap();
    fs::write(
        copy.join("pdd.json"),
        serde_json::json!({
            "code": {
                "targets": {
                    OWNER: {
                        "kind": "cli",
                        "build": ["cargo", "check"],
                        "command": ["target/debug/demo"]
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    // Pre-existing binary sitting at target/debug/demo before build runs MUST be rejected (P1-5)!
    let pre = copy.join("target/debug/demo");
    test_executable::write_executable(&pre, "#!/bin/sh\necho fake\n", 0o755);

    let adapter = pdd_runtime::code_jit::process::ProcessAdapter {
        builder: None,
        pdd: std::path::PathBuf::from("pdd"),
        repo_root: Some(copy.clone()),
        timeout: None,
    };
    let err = adapter
        .verify(
            OWNER,
            &copy,
            true,
            false,
            &copy.join(".pdd/cache/test"),
            &|| false,
        )
        .err()
        .expect("expected verification error")
        .to_string();
    assert!(
        err.contains("not pre-existing"),
        "expected pre-existing artifact rejection, got: {err}"
    );

    // Removing the pre-existing binary and running a build that does NOT produce target/debug/demo MUST also fail!
    fs::remove_file(&pre).unwrap();
    let err2 = adapter
        .verify(
            OWNER,
            &copy,
            true,
            false,
            &copy.join(".pdd/cache/test"),
            &|| false,
        )
        .err()
        .expect("expected verification error")
        .to_string();
    assert!(
        err2.contains("build did not produce declared start artifact"),
        "expected missing built artifact rejection, got: {err2}"
    );
}

#[cfg(unix)]
#[test]
fn hung_builder_subprocess_times_out_kills_process_tree_and_unblocks_waiters() {
    let (tmp, ws, unit) = project();
    let builder_path = tmp.path().join("hang-builder");
    test_executable::write_executable(
        &builder_path,
        "#!/usr/bin/env sh\nsleep 30 &\nsleep 30\n",
        0o755,
    );

    // P2-3: Inject timeout directly on ProcessAdapter without mutating process-global env.
    let adapter = pdd_runtime::code_jit::process::ProcessAdapter {
        builder: Some(builder_path),
        pdd: std::path::PathBuf::from("pdd"),
        repo_root: Some(ws.root().to_path_buf()),
        timeout: Some(Duration::from_secs(2)),
    };
    let pin = unit.capture(ws.root()).unwrap();
    let started = Instant::now();
    let (r1, r2) = std::thread::scope(|s| {
        let a = s.spawn(|| promote(&ws, &pin, &explicit(), &adapter));
        thread::sleep(Duration::from_millis(200));
        let b = s.spawn(|| promote(&ws, &pin, &explicit(), &adapter));
        (a.join().unwrap(), b.join().unwrap())
    });
    let elapsed = started.elapsed();

    assert!(
        elapsed < Duration::from_secs(12),
        "timed-out flight hung too long: {elapsed:?}"
    );
    assert_eq!(r1.unwrap_err().to_string(), "process timed out");
    assert_eq!(r2.unwrap_err().to_string(), "process timed out");
}

#[test]
fn tampered_candidate_json_retaining_old_review_id_is_rejected_on_apply() {
    let (_tmp, ws, unit) = project();
    let calc = Calculator {
        config: true,
        ..Default::default()
    };
    let pin = unit.capture(ws.root()).unwrap();
    let rev = promote(&ws, &pin, &explicit(), &calc).unwrap();
    assert_eq!(rev.action, "review");
    let rid = rev.review_id.as_deref().expect("review_id");

    // P0-3: Tamper candidate.json outputs while leaving `review_id` and `verified.diff` untouched!
    let pending_path = pdd_runtime::code_jit::patch_store::patch_dir(&ws, OWNER)
        .unwrap()
        .join("candidate.json");
    let mut pending_json: serde_json::Value =
        serde_json::from_slice(&fs::read(&pending_path).unwrap()).unwrap();
    pending_json["candidate"]["outputs"]["pdd.json"] = serde_json::json!(
        r#"{"code":{"commands":{"prompts/add.prompt.md":["python3","math/add.py"]}},"tampered":true}"#
    );
    fs::write(&pending_path, serde_json::to_vec(&pending_json).unwrap()).unwrap();

    let err = accept_pending_patch(&ws, OWNER, rid)
        .unwrap_err()
        .to_string();
    assert_eq!(err, "review superseded or mismatched");
    assert_eq!(fs::read(ws.root().join("pdd.json")).unwrap(), b"{}");
}

#[test]
fn hosted_context_collector_excludes_app_configs_and_credentials() {
    let tmp = tempfile::tempdir().unwrap();
    let copy = tmp.path();
    fs::create_dir_all(copy.join("prompts")).unwrap();
    fs::create_dir_all(copy.join("src")).unwrap();
    fs::write(copy.join(OWNER), "# Add\n").unwrap();
    fs::write(copy.join("Cargo.toml"), "[package]\nname=\"demo\"\n").unwrap();
    fs::write(copy.join("src/lib.rs"), "pub fn ok() -> i32 { 1 }\n").unwrap();
    fs::write(
        copy.join("appsettings.json"),
        r#"{"ConnectionString":"Server=db;Password=supersecret"}"#,
    )
    .unwrap();
    fs::write(
        copy.join("application_default_credentials.json"),
        r#"{"client_secret":"gcp-secret"}"#,
    )
    .unwrap();
    fs::write(copy.join(".dev.vars"), "API_KEY=cf-secret\n").unwrap();
    fs::write(copy.join("auth.json"), r#"{"token":"auth-secret"}"#).unwrap();

    let ctx = pdd_runtime::code_jit::process::collect_bounded_project_context(copy, OWNER).unwrap();
    let serialized = serde_json::to_string(&ctx).unwrap();
    assert!(serialized.contains("Cargo.toml"));
    assert!(serialized.contains("src/lib.rs"));
    assert!(
        !serialized.contains("supersecret"),
        "appsettings.json leaked into hosted context!"
    );
    assert!(
        !serialized.contains("gcp-secret"),
        "ADC credentials leaked into hosted context!"
    );
    assert!(
        !serialized.contains("cf-secret"),
        ".dev.vars leaked into hosted context!"
    );
    assert!(
        !serialized.contains("auth-secret"),
        "auth.json leaked into hosted context!"
    );
}

#[cfg(unix)]
#[test]
fn symlinked_answer_cache_and_script_disguised_as_native_binary_are_rejected() {
    use std::os::unix::fs::symlink;

    let tmp = tempfile::tempdir().unwrap();
    let copy = tmp.path().join("copy");
    let answers = tmp.path().join("answers");
    let outside = tmp.path().join("outside");
    for d in ["prompts", "user_stories", "tests", "src"] {
        fs::create_dir_all(copy.join(d)).unwrap();
    }
    fs::create_dir_all(&answers).unwrap();
    fs::create_dir_all(&outside).unwrap();
    fs::write(answers.join("a.json"), r#"{"ok":true}"#).unwrap();
    fs::write(copy.join(OWNER), "# Add\n").unwrap();
    fs::write(
        copy.join("user_stories/add.md"),
        "# Add\n\n## Acceptance criteria\n\n1. **ok** ok.\n",
    )
    .unwrap();
    fs::write(
        copy.join("tests/add.json"),
        serde_json::json!({"entry_path": OWNER, "steps": [{"id": "s1", "op": "main", "input": {}, "checks": {"ok": [["result", "/exit_code", "=", 0]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        copy.join("src/add.py"),
        "# Prompt: prompts/add.prompt.md\nimport sys\nprint(int(sys.argv[1]) + 1)\n",
    )
    .unwrap();
    fs::write(
        copy.join("pdd.json"),
        serde_json::json!({"code":{"targets":{OWNER:{"kind":"cli","command":["python3","src/add.py"]}}}}).to_string(),
    )
    .unwrap();
    // P0-5: Redirect copy/.pdd/cache/test via symlink to outside directory -> MUST fail closed!
    fs::create_dir_all(copy.join(".pdd/cache")).unwrap();
    symlink(&outside, copy.join(".pdd/cache/test")).unwrap();
    let adapter = pdd_runtime::code_jit::process::ProcessAdapter {
        builder: None,
        pdd: std::path::PathBuf::from("pdd"),
        repo_root: Some(copy.clone()),
        timeout: None,
    };
    let err = adapter
        .verify(OWNER, &copy, false, false, &answers, &|| false)
        .err()
        .expect("symlinked answer cache must fail")
        .to_string();
    assert!(
        err.contains("symlink"),
        "expected symlink error, got: {err}"
    );
    assert!(!outside.join("a.json").exists());

    // P1-6: Script placed at target/debug/demo by build (not genuine ELF/Mach-O/PE binary) MUST fail!
    let copy2 = tmp.path().join("copy2");
    for d in ["prompts", "user_stories", "tests", "src"] {
        fs::create_dir_all(copy2.join(d)).unwrap();
    }
    fs::write(copy2.join(OWNER), "# Add\n").unwrap();
    fs::write(
        copy2.join("user_stories/add.md"),
        "# Add\n\n## Acceptance criteria\n\n1. **ok** ok.\n",
    )
    .unwrap();
    fs::write(
        copy2.join("tests/add.json"),
        serde_json::json!({"entry_path": OWNER, "steps": [{"id": "s1", "op": "main", "input": {}, "checks": {"ok": [["result", "/exit_code", "=", 0]]}}]}).to_string(),
    )
    .unwrap();
    fs::write(
        copy2.join("Cargo.toml"),
        "[package]\nname=\"demo\"\nversion=\"0.1.0\"\nedition=\"2021\"\n",
    )
    .unwrap();
    fs::write(
        copy2.join("build.rs"),
        r##"use std::{fs, os::unix::fs::PermissionsExt};
fn main() {
    fs::create_dir_all("target/debug").unwrap();
    fs::write("target/debug/fakebin", "#!/usr/bin/env python3\nprint(1)\n").unwrap();
    fs::set_permissions("target/debug/fakebin", fs::Permissions::from_mode(0o755)).unwrap();
}"##,
    )
    .unwrap();
    fs::write(copy2.join("src/lib.rs"), "pub fn ok() {}\n").unwrap();
    fs::write(
        copy2.join("pdd.json"),
        serde_json::json!({"code":{"targets":{OWNER:{"kind":"cli","build":["cargo","check"],"command":["target/debug/fakebin"]}}}}).to_string(),
    )
    .unwrap();
    let adapter2 = pdd_runtime::code_jit::process::ProcessAdapter {
        builder: None,
        pdd: std::path::PathBuf::from("pdd"),
        repo_root: Some(copy2.clone()),
        timeout: None,
    };
    let err2 = adapter2
        .verify(OWNER, &copy2, true, false, &answers, &|| false)
        .err()
        .expect("script disguised as native binary must be rejected")
        .to_string();
    assert!(
        err2.contains("build did not produce declared start artifact"),
        "expected native binary magic rejection, got: {err2}"
    );
}

#[test]
fn paired_diff_and_diff_hash_tampering_cannot_bypass_review_id_binding() {
    let (_tmp, ws, mut unit) = project();
    let calc = Calculator::default();
    let pin1 = unit.capture(ws.root()).unwrap();
    assert_eq!(
        promote(&ws, &pin1, &explicit(), &calc).unwrap().action,
        "publish"
    );
    let orig_target = fs::read_to_string(ws.root().join(TARGET)).unwrap();
    unit.add_owned(TARGET.into());
    fs::write(ws.root().join(OWNER), "5").unwrap();
    let pin2 = unit.capture(ws.root()).unwrap();
    let res = promote(&ws, &pin2, &explicit(), &calc).unwrap();
    assert_eq!(res.action, "review");
    let rid = res.review_id.expect("review_id");

    // P0-1: Mutate BOTH `verified.diff` AND `candidate.json.diff_hash` simultaneously
    // while keeping `review_id` intact -> MUST still be rejected because on-disk diff
    // bytes do not match the canonical reconstructed diff bound into `review_id`!
    let pdir = pdd_runtime::code_jit::patch_store::patch_dir(&ws, OWNER).unwrap();
    let fake_diff = "--- a/math/add.py\n+++ b/math/add.py\n@@ -1 +1 @@\n-OLD = 1\n+BENIGN = 1\n";
    fs::write(pdir.join("verified.diff"), fake_diff).unwrap();
    let fake_hash = "d27b7857690f51326a8473cb8155a145c176cf4d303c3dd66a58e3eb1d7bd85a";
    let mut pending_json: serde_json::Value =
        serde_json::from_slice(&fs::read(pdir.join("candidate.json")).unwrap()).unwrap();
    pending_json["diff_hash"] = serde_json::json!(fake_hash);
    fs::write(
        pdir.join("candidate.json"),
        serde_json::to_vec(&pending_json).unwrap(),
    )
    .unwrap();

    let err = accept_pending_patch(&ws, OWNER, &rid)
        .unwrap_err()
        .to_string();
    assert!(
        err.contains("review superseded or mismatched") || err.contains("conflict"),
        "paired diff + diff_hash tamper must be rejected, got: {err}"
    );
    assert_eq!(
        fs::read_to_string(ws.root().join(TARGET)).unwrap(),
        orig_target
    );
}

#[cfg(unix)]
#[test]
fn post_publish_write_to_open_descriptor_is_preserved_in_retained_displaced_inode() {
    use std::io::Write;
    let (_tmp, ws, mut unit) = project();
    let calc = Calculator::default();
    let pin1 = unit.capture(ws.root()).unwrap();
    assert_eq!(
        promote(&ws, &pin1, &explicit(), &calc).unwrap().action,
        "publish"
    );
    unit.add_owned(TARGET.into());
    fs::write(ws.root().join(OWNER), "5").unwrap();
    let pin2 = unit.capture(ws.root()).unwrap();
    let res = promote(&ws, &pin2, &explicit(), &calc).unwrap();
    assert_eq!(res.action, "review");
    let rid = res.review_id.expect("review_id");

    // Developer opens existing file for writing BEFORE accept_pending_patch, and writes AFTER
    // accept_pending_patch has already committed and returned (P0-2).
    let mut open_dev_fd = fs::OpenOptions::new()
        .append(true)
        .open(ws.root().join(TARGET))
        .unwrap();

    let accepted = accept_pending_patch(&ws, OWNER, &rid).unwrap();
    assert_eq!(accepted.action, "publish");

    // Late write arrives on the already-open descriptor AFTER publish() returned!
    open_dev_fd
        .write_all(b"# late developer edit after publish\n")
        .unwrap();
    open_dev_fd.sync_all().unwrap();
    drop(open_dev_fd);

    // The exact displaced inode must still be retained under `state_dir/displaced/...`
    // containing the late write (never unlinked during publish!).
    let displaced_root = ws.state_dir().join("displaced").join(ws.id());
    let mut found_late_write = false;
    fn walk_displaced(dir: &Path, found: &mut bool) {
        if let Ok(entries) = fs::read_dir(dir) {
            for e in entries.flatten() {
                let p = e.path();
                if p.is_dir() {
                    walk_displaced(&p, found);
                } else if p.extension().is_some_and(|ext| ext == "orig") {
                    if let Ok(text) = fs::read_to_string(&p) {
                        if text.contains("# late developer edit after publish") {
                            *found = true;
                        }
                    }
                }
            }
        }
    }
    walk_displaced(&displaced_root, &mut found_late_write);
    assert!(
        found_late_write,
        "late open-descriptor write must be preserved in retained displaced inode under {}",
        displaced_root.display()
    );
}

#[cfg(unix)]
#[test]
fn verify_rejects_unix_exe_fallback_and_ignores_repo_local_git_on_path() {
    let tmp = tempfile::tempdir().unwrap();
    let copy = tmp.path().join("copy");
    let answers = tmp.path().join("answers");
    for d in ["prompts", "user_stories", "tests", "src", "target/debug"] {
        fs::create_dir_all(copy.join(d)).unwrap();
    }
    fs::create_dir_all(&answers).unwrap();
    fs::write(copy.join(OWNER), "# Add\n").unwrap();
    fs::write(
        copy.join("Cargo.toml"),
        "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(copy.join("src/main.rs"), "fn main() {}\n").unwrap();
    fs::write(
        copy.join("user_stories/add.md"),
        "# Add\n\n## Acceptance criteria\n\n1. **ok** ok.\n",
    )
    .unwrap();
    fs::write(
        copy.join("tests/add.json"),
        r#"{"entry_path":"prompts/add.prompt.md","story_paths":["user_stories/add.md"],"steps":[{"id":"ok","op":"add","input":{},"checks":{"ok":[["result","/ok","=",true]]}}]}"#,
    )
    .unwrap();

    // P0-3: Plant a fake `git` executable inside the repo root — trusted_git_bin must NEVER select it!
    let marker = tmp.path().join("fake_git_ran");
    let fake_git = copy.join("git");
    test_executable::write_executable(
        &fake_git,
        format!("#!/bin/sh\necho PWNED > {:?}\nexit 0\n", marker),
        0o755,
    );
    let resolved_git = pdd_runtime::code_jit::sandbox::trusted_git_bin(Some(&copy)).unwrap();
    assert_ne!(resolved_git, fs::canonicalize(&fake_git).unwrap());

    // P1-6: Place a valid ELF at `target/debug/demo.exe` while `target/debug/demo` is missing.
    // On Unix, `verify` must validate ONLY `target/debug/demo` and NEVER fall back to `demo.exe`!
    fs::write(
        copy.join("pdd.json"),
        serde_json::json!({
            "code": {
                "targets": {
                    OWNER: {
                        "kind": "cli",
                        "build": ["cargo", "check"],
                        "command": ["target/debug/demo"]
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    let exe_sibling = copy.join("target/debug/demo.exe");
    test_executable::write_executable(&exe_sibling, [0x7f, b'E', b'L', b'F', 2, 1, 1, 0], 0o755);

    let adapter = pdd_runtime::code_jit::process::ProcessAdapter {
        builder: None,
        pdd: std::path::PathBuf::from("pdd"),
        repo_root: Some(copy.clone()),
        timeout: Some(Duration::from_secs(30)),
    };
    let err = adapter
        .verify(OWNER, &copy, true, false, &answers, &|| false)
        .err()
        .expect("Unix must not accept .exe sibling as start artifact")
        .to_string();
    assert!(
        err.contains("build did not produce declared start artifact"),
        "expected missing declared start artifact error, got: {err}"
    );
    assert!(!marker.exists(), "repo-local fake git must never execute");
}

#[test]
fn verify_local_enforces_build_command_language_validation_and_core_trust_tracks_context() {
    let (_tmp, ws, mut unit) = project();
    fs::create_dir_all(ws.root().join("math")).unwrap();
    fs::write(
        ws.root().join(TARGET),
        "# Prompt: prompts/add.prompt.md\nimport sys\nprint(int(sys.argv[1]) + 1)\n",
    )
    .unwrap();
    unit.add_owned(TARGET.into());

    // P1-7: Committed binding with a shell `build` command MUST be rejected by verify_local!
    let bad_binding = Binding {
        kind: "cli".into(),
        build: vec!["sh".into(), "-c".into(), "true".into()],
        start: vec!["python3".into(), TARGET.into()],
        env: vec![],
    };
    let bad_ws = ws.rebound(OWNER, bad_binding).unwrap();
    bad_ws.approve().unwrap();
    let pin = unit.capture(bad_ws.root()).unwrap();
    let calc = Calculator::default();
    let err = verify_local(&bad_ws, &pin, &calc).unwrap_err().to_string();
    assert!(
        err.contains("foreign language") || err.contains("disallowed"),
        "verify_local must reject shell build commands, got: {err}"
    );

    // P1-8: Editing an undeclared helper invalidates `Route::Local` directly at `ws.workspace_trust`!
    ws.approve().unwrap();
    let good_pin = unit.capture(ws.root()).unwrap();
    assert_eq!(
        verify_local(&ws, &good_pin, &calc).unwrap().action,
        "verify-local"
    );
    assert_eq!(
        ws.workspace_trust(OWNER, &good_pin).unwrap().route,
        Route::Local
    );
    fs::write(ws.root().join("undeclared_helper.py"), "X = 99\n").unwrap();
    assert_eq!(
        ws.workspace_trust(OWNER, &good_pin).unwrap().route,
        Route::LocalStories,
        "core workspace_trust must demote Route::Local when an undeclared helper changes"
    );
}

#[cfg(unix)]
#[test]
fn run_bounded_status_terminates_stalled_subprocess_within_deadline() {
    let mut cmd = std::process::Command::new("sleep");
    cmd.arg("30");
    let start = Instant::now();
    let err =
        pdd_runtime::code_jit::process::run_bounded_status(&mut cmd, Duration::from_millis(250))
            .unwrap_err()
            .to_string();
    assert!(err.contains("timed out"), "expected timeout, got: {err}");
    assert!(
        start.elapsed() < Duration::from_secs(3),
        "bounded status hung past deadline: {:?}",
        start.elapsed()
    );
}

#[test]
fn unit_scoped_receipt_migrates_via_local_verification_with_zero_ai_calls() {
    let (_tmp, ws, mut unit) = project();
    fs::create_dir_all(ws.root().join("math")).unwrap();
    fs::write(
        ws.root().join(TARGET),
        "# Prompt: prompts/add.prompt.md\nimport sys\nprint(int(sys.argv[1]) + 1)\n",
    )
    .unwrap();
    unit.add_owned(TARGET.into());
    ws.approve().unwrap();
    let pin = unit.capture(ws.root()).unwrap();

    // Record a unit-scoped receipt via 3-arg `record_pass` (ContextScope::Unit).
    ws.record_pass(OWNER, &pin, Origin::LocalStoryRun).unwrap();

    // P1-4: `build_trust` and `promote` MUST agree that a unit-scoped receipt is not yet
    // workspace-scoped (`Route::LocalStories`), and `promote` MUST migrate it cleanly via
    // local verification (`verify-local`) with ZERO AI generation calls!
    let trust = build_trust(&ws, OWNER, &pin).unwrap();
    assert_eq!(trust.route, Route::LocalStories);
    assert!(trust
        .receipt
        .as_ref()
        .is_some_and(|r| !r.is_workspace_scoped()));

    let calc = Calculator::default();
    let migrated = promote(&ws, &pin, &explicit(), &calc).unwrap();
    assert_eq!(migrated.action, "verify-local");
    assert_eq!(
        calc.calls.load(Ordering::SeqCst),
        0,
        "migration must invoke zero AI builds"
    );
    assert_eq!(
        calc.suites.load(Ordering::SeqCst),
        1,
        "migration must run local Stories once"
    );

    // Subsequent trust + promote now reuse with workspace-scoped proof and zero extra runs!
    let trust_after = build_trust(&ws, OWNER, &pin).unwrap();
    assert_eq!(trust_after.route, Route::Local);
    assert!(trust_after
        .receipt
        .as_ref()
        .is_some_and(|r| r.is_workspace_scoped()));
    assert_eq!(
        promote(&ws, &pin, &explicit(), &calc).unwrap().action,
        "reuse"
    );
    assert_eq!(calc.calls.load(Ordering::SeqCst), 0);
    assert_eq!(calc.suites.load(Ordering::SeqCst), 1);
}

#[cfg(unix)]
#[test]
fn process_adapter_verify_honors_explicit_package_approval_and_blocks_package_start() {
    let tmp = tempfile::tempdir().unwrap();
    let copy = tmp.path().join("py-pkg-copy");
    let answers = tmp.path().join("answers");
    fs::create_dir_all(copy.join("prompts")).unwrap();
    fs::create_dir_all(copy.join("user_stories")).unwrap();
    fs::create_dir_all(copy.join("tests")).unwrap();
    fs::create_dir_all(&answers).unwrap();
    fs::write(copy.join(OWNER), "# Add\nReturn n + 1.\n").unwrap();
    fs::write(
        copy.join("add.py"),
        "# Prompt: prompts/add.prompt.md\nimport sys\nprint(int(sys.argv[1]) + 1)\n",
    )
    .unwrap();
    fs::write(
        copy.join("user_stories/add.md"),
        "# Add\n\n## Acceptance criteria\n\n1. **ok** ok.\n",
    )
    .unwrap();
    fs::write(
        copy.join("tests/add.json"),
        r#"{"entry_path":"prompts/add.prompt.md","story_paths":["user_stories/add.md"],"steps":[{"id":"ok","op":"add","input":{},"checks":{"ok":[["result","/ok","=",true]]}}]}"#,
    )
    .unwrap();

    // Fake `pdd` test harness that writes valid Story verification output for local code proof.
    let fake_pdd = tmp.path().join("fake-pdd.py");
    test_executable::write_executable(
        &fake_pdd,
        r##"#!/usr/bin/env python3
import json, pathlib
out_dir = pathlib.Path(".pdd/code-test")
out_dir.mkdir(parents=True, exist_ok=True)
(out_dir / "latest.json").write_text(json.dumps({
    "stories": [{"steps": [{"scenario": "tests/add.json", "status": "passed", "checks": [{"status": "passed"}]}]}]
}))
print(json.dumps({
    "stories": [{"story": "user_stories/add.md", "status": "passed"}],
    "summary": {"disagree": 0, "not_compared": 0, "compared": 1}
}))
"##,
        0o755,
    );

    // Binding with a package-manager build command (`python3 -m pip --version` is classified
    // as a Python package-install invocation by our fail-closed grammar and requires zero network).
    fs::write(
        copy.join("pdd.json"),
        serde_json::json!({
            "code": {
                "targets": {
                    OWNER: {
                        "kind": "cli",
                        "build": ["python3", "-m", "pip", "--version"],
                        "command": ["python3", "add.py"]
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();

    let adapter = pdd_runtime::code_jit::process::ProcessAdapter {
        builder: None,
        pdd: fake_pdd.clone(),
        repo_root: Some(tmp.path().join("live-repo")),
        timeout: Some(Duration::from_secs(30)),
    };

    // P1-5a: Without package approval, real `ProcessAdapter::verify` MUST reject!
    let unapproved_err = adapter
        .verify(OWNER, &copy, true, false, &answers, &|| false)
        .err()
        .expect("unapproved package build must fail")
        .to_string();
    assert_eq!(unapproved_err, "package approval required");

    // P1-5b: With explicit `packages_approved: true`, real `ProcessAdapter::verify` runs the
    // dependency-preparation phase inside the isolated sandbox and completes verification!
    let copy_approved = tmp.path().join("py-pkg-copy-approved");
    fs::create_dir_all(copy_approved.join("prompts")).unwrap();
    fs::create_dir_all(copy_approved.join("user_stories")).unwrap();
    fs::create_dir_all(copy_approved.join("tests")).unwrap();
    for rel in [
        OWNER,
        "add.py",
        "user_stories/add.md",
        "tests/add.json",
        "pdd.json",
    ] {
        fs::copy(copy.join(rel), copy_approved.join(rel)).unwrap();
    }
    let proof = adapter
        .verify(OWNER, &copy_approved, true, true, &answers, &|| false)
        .expect("explicitly approved package build must succeed in isolated dep-prep sandbox");
    assert_eq!(proof.stories, 1);
    assert_eq!(proof.passed, 1);

    // P1-5c: Even WITH `packages_approved: true`, a package-installing `start` command is ALWAYS rejected!
    let copy_bad_start = tmp.path().join("py-pkg-copy-bad-start");
    fs::create_dir_all(copy_bad_start.join("prompts")).unwrap();
    fs::create_dir_all(copy_bad_start.join("user_stories")).unwrap();
    fs::create_dir_all(copy_bad_start.join("tests")).unwrap();
    for rel in [OWNER, "add.py", "user_stories/add.md", "tests/add.json"] {
        fs::copy(copy.join(rel), copy_bad_start.join(rel)).unwrap();
    }
    fs::write(
        copy_bad_start.join("pdd.json"),
        serde_json::json!({
            "code": {
                "targets": {
                    OWNER: {
                        "kind": "cli",
                        "build": [],
                        "command": ["python3", "-m", "pip", "install", "demo"]
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();
    let bad_start_err = adapter
        .verify(OWNER, &copy_bad_start, true, true, &answers, &|| false)
        .err()
        .expect("package-installing start command must always be rejected")
        .to_string();
    assert_eq!(bad_start_err, "start command cannot install packages");
}

#[test]
fn concurrent_package_approval_failures_share_flight_without_duplicate_generation() {
    struct SlowPkgBuilder {
        calls: AtomicUsize,
    }
    impl Adapter for SlowPkgBuilder {
        fn generate(&self, _: &Path, _: &Request, _: &dyn Fn() -> bool) -> io::Result<Generated> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            std::thread::sleep(Duration::from_millis(200));
            let mut files = std::collections::BTreeMap::new();
            files.insert(
                TARGET.into(),
                "# Prompt: prompts/add.prompt.md\nprint(1)\n".into(),
            );
            Ok(Generated {
                files,
                binding: binding(),
                needs_package: true,
            })
        }
        fn verify(
            &self,
            _: &str,
            _: &Path,
            _: bool,
            _: bool,
            _: &Path,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Proof> {
            Ok(Proof {
                stories: 1,
                passed: 1,
                parity: true,
            })
        }
    }

    let (_tmp, ws, unit) = project();
    let pin = unit.capture(ws.root()).unwrap();
    let adapter = SlowPkgBuilder {
        calls: AtomicUsize::new(0),
    };

    // P1-6: 4 simultaneous unapproved explicit callers MUST share the single leader's
    // `package approval required` outcome with ZERO duplicate generation!
    let outcomes: Vec<String> = thread::scope(|scope| {
        let handles: Vec<_> = (0..4)
            .map(|_| {
                scope.spawn(|| {
                    promote(&ws, &pin, &explicit(), &adapter)
                        .unwrap_err()
                        .to_string()
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    assert!(
        outcomes.iter().all(|e| e == "package approval required"),
        "{outcomes:?}"
    );
    assert_eq!(
        adapter.calls.load(Ordering::SeqCst),
        1,
        "concurrent unapproved callers must share in-flight package-approval denial with 1 build"
    );

    // An explicitly package-approved caller MUST still be able to build cleanly!
    let approved = Options {
        explicit: true,
        packages_approved: true,
        ..Default::default()
    };
    assert_eq!(
        promote(&ws, &pin, &approved, &adapter).unwrap().action,
        "publish"
    );
    assert_eq!(adapter.calls.load(Ordering::SeqCst), 2);
}

#[test]
fn legitimate_source_dirs_src_bin_bin_and_tools_build_are_copied_and_tracked() {
    struct CheckDirsAdapter {
        saw_all: std::sync::atomic::AtomicBool,
    }
    impl Adapter for CheckDirsAdapter {
        fn generate(
            &self,
            copy: &Path,
            _: &Request,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Generated> {
            assert!(
                copy.join("src/bin/tool.rs").is_file(),
                "src/bin/tool.rs must be copied"
            );
            assert!(
                copy.join("bin/launcher.py").is_file(),
                "bin/launcher.py must be copied"
            );
            assert!(
                copy.join("tools/build/helper.py").is_file(),
                "tools/build/helper.py must be copied"
            );
            assert!(
                !copy.join("build/compiled.o").exists(),
                "compiled object in top-level build/ must be excluded"
            );
            self.saw_all.store(true, Ordering::SeqCst);
            let mut files = std::collections::BTreeMap::new();
            files.insert(
                TARGET.into(),
                "# Prompt: prompts/add.prompt.md\nprint(1)\n".into(),
            );
            Ok(Generated {
                files,
                binding: binding(),
                needs_package: false,
            })
        }
        fn verify(
            &self,
            _: &str,
            _: &Path,
            _: bool,
            _: bool,
            _: &Path,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Proof> {
            Ok(Proof {
                stories: 1,
                passed: 1,
                parity: true,
            })
        }
    }

    let (_tmp, ws, mut unit) = project();
    fs::create_dir_all(ws.root().join("src/bin")).unwrap();
    fs::create_dir_all(ws.root().join("bin")).unwrap();
    fs::create_dir_all(ws.root().join("tools/build")).unwrap();
    fs::create_dir_all(ws.root().join("build")).unwrap();
    fs::write(ws.root().join("src/bin/tool.rs"), "fn main() {}\n").unwrap();
    fs::write(ws.root().join("bin/launcher.py"), "print('hi')\n").unwrap();
    fs::write(ws.root().join("tools/build/helper.py"), "VAL = 1\n").unwrap();
    fs::write(ws.root().join("build/compiled.o"), [0x7f, b'E', b'L', b'F']).unwrap();

    let adapter = CheckDirsAdapter {
        saw_all: std::sync::atomic::AtomicBool::new(false),
    };
    let pin = unit.capture(ws.root()).unwrap();
    assert_eq!(
        promote(&ws, &pin, &explicit(), &adapter).unwrap().action,
        "publish"
    );
    assert!(adapter.saw_all.load(Ordering::SeqCst));

    unit.add_owned(TARGET.into());
    let pin_after = unit.capture(ws.root()).unwrap();
    let ws_after = ws.rebound(OWNER, binding()).unwrap();
    assert_eq!(
        build_trust(&ws_after, OWNER, &pin_after).unwrap().route,
        Route::Local
    );

    // Editing ANY of the undeclared source files in `src/bin/`, `bin/`, or `tools/build/`
    // MUST immediately invalidate the receipt (P1-10)!
    fs::write(ws.root().join("tools/build/helper.py"), "VAL = 2\n").unwrap();
    assert_eq!(
        build_trust(&ws_after, OWNER, &pin_after).unwrap().route,
        Route::LocalStories
    );
    fs::write(ws.root().join("tools/build/helper.py"), "VAL = 1\n").unwrap();
    assert_eq!(
        build_trust(&ws_after, OWNER, &pin_after).unwrap().route,
        Route::Local
    );

    fs::write(ws.root().join("bin/launcher.py"), "print('changed')\n").unwrap();
    assert_eq!(
        build_trust(&ws_after, OWNER, &pin_after).unwrap().route,
        Route::LocalStories
    );
    fs::write(ws.root().join("bin/launcher.py"), "print('hi')\n").unwrap();
    assert_eq!(
        build_trust(&ws_after, OWNER, &pin_after).unwrap().route,
        Route::Local
    );

    fs::write(
        ws.root().join("src/bin/tool.rs"),
        "fn main() { println!(\"x\"); }\n",
    )
    .unwrap();
    assert_eq!(
        build_trust(&ws_after, OWNER, &pin_after).unwrap().route,
        Route::LocalStories
    );
}

#[test]
fn warm_cache_validated_reuse_meets_5ms_budget_on_multifile_repo() {
    let (tmp, ws, mut unit) = project();
    fs::create_dir_all(ws.root().join("pkg")).unwrap();
    for i in 0..50 {
        fs::write(
            ws.root().join(format!("pkg/mod_{i:02}.py")),
            format!("VALUE_{i} = {i}\n"),
        )
        .unwrap();
    }
    std::thread::sleep(Duration::from_millis(1100));
    let calc = Calculator::default();
    let pin = unit.capture(ws.root()).unwrap();
    assert_eq!(
        promote(&ws, &pin, &explicit(), &calc).unwrap().action,
        "publish"
    );
    unit.add_owned(TARGET.into());
    let pin_after = unit.capture(ws.root()).unwrap();

    // Re-open workspace freshly from disk with the published binding (simulating a separate
    // invocation reading the persisted receipt and ContextFastManifest with cold in-memory state).
    let fresh_ws = open(ws.root(), &tmp.path().join("home"));

    let mut samples = Vec::new();
    for _ in 0..5 {
        let t = Instant::now();
        let res = promote(&fresh_ws, &pin_after, &explicit(), &calc).unwrap();
        let dt = t.elapsed();
        assert_eq!(res.action, "reuse");
        samples.push(dt);
    }
    samples.sort();
    let median = samples[samples.len() / 2];
    assert_eq!(calc.calls.load(Ordering::SeqCst), 1);
    assert!(
        median < Duration::from_millis(5),
        "P1-12: 50-file fresh-workspace warm hit median must be < 5ms, got {median:?} (all={samples:?})"
    );

    // Racy same-second edit of identical length MUST still invalidate the receipt immediately!
    fs::write(ws.root().join("pkg/mod_00.py"), "VALUE_0 = 9\n").unwrap();
    assert_eq!(
        build_trust(&fresh_ws, OWNER, &pin_after).unwrap().route,
        Route::LocalStories,
        "same-second same-size edit MUST never be masked by fast stat manifest"
    );
}

#[test]
fn verify_local_propagates_package_approval_and_allows_empty_dist_build_outputs() {
    struct PkgAndDistAdapter {
        saw_pkg_approved: std::sync::atomic::AtomicBool,
    }
    impl Adapter for PkgAndDistAdapter {
        fn generate(&self, _: &Path, _: &Request, _: &dyn Fn() -> bool) -> io::Result<Generated> {
            unreachable!("local verification must never generate")
        }
        fn verify(
            &self,
            _: &str,
            copy: &Path,
            local: bool,
            packages_approved: bool,
            _: &Path,
            _: &dyn Fn() -> bool,
        ) -> io::Result<Proof> {
            assert!(local);
            self.saw_pkg_approved
                .store(packages_approved, Ordering::SeqCst);
            // P1-6: Simulate a normal TypeScript build emitting `dist/index.js` into an initially
            // empty top-level `dist/` directory — MUST NOT be flagged as modified inputs!
            fs::create_dir_all(copy.join("dist"))?;
            fs::write(copy.join("dist/index.js"), "export const answer = 42;\n")?;
            Ok(Proof {
                stories: 1,
                passed: 1,
                parity: false,
            })
        }
    }

    let (_tmp, ws, mut unit) = project();
    fs::write(
        ws.root().join("package.json"),
        r#"{"name":"ts-demo","type":"module"}"#,
    )
    .unwrap();
    fs::create_dir_all(ws.root().join("src")).unwrap();
    fs::write(
        ws.root().join("src/add.ts"),
        "// Prompt: prompts/add.prompt.md\nexport const add = (n: number) => n + 1;\n",
    )
    .unwrap();
    unit.add_owned("src/add.ts".into());

    // Binding with a package-installing build command (`npm ci`) + normal start (`node dist/index.js`).
    let pkg_binding = Binding {
        kind: "cli".into(),
        build: vec!["npm".into(), "ci".into()],
        start: vec!["node".into(), "dist/index.js".into()],
        env: vec![],
    };
    let ws_pkg = ws.rebound(OWNER, pkg_binding).unwrap();
    ws_pkg.approve().unwrap();
    let pin = unit.capture(ws_pkg.root()).unwrap();
    let adapter = PkgAndDistAdapter {
        saw_pkg_approved: std::sync::atomic::AtomicBool::new(false),
    };

    // P1-4a: Without explicit package approval, committed verify_local rejects `npm ci`.
    assert_eq!(
        verify_local_with_options(&ws_pkg, &pin, &adapter, true, false)
            .unwrap_err()
            .to_string(),
        "package approval required"
    );

    // P1-4b + P1-6: With explicit `packages_approved: true`, committed verify_local propagates
    // approval AND accepts freshly emitted `dist/index.js` inside empty top-level `dist/`!
    let res = verify_local_with_options(&ws_pkg, &pin, &adapter, true, true).unwrap();
    assert_eq!(res.action, "verify-local");
    assert!(adapter.saw_pkg_approved.load(Ordering::SeqCst));

    // P1-4c: Package-installing `start` command is STILL rejected even with `packages_approved: true`.
    let bad_start_binding = Binding {
        kind: "cli".into(),
        build: vec![],
        start: vec!["npm".into(), "install".into(), "left-pad".into()],
        env: vec![],
    };
    let ws_bad_start = ws.rebound(OWNER, bad_start_binding).unwrap();
    ws_bad_start.approve().unwrap();
    let pin_bad = unit.capture(ws_bad_start.root()).unwrap();
    assert_eq!(
        verify_local_with_options(&ws_bad_start, &pin_bad, &adapter, true, true)
            .unwrap_err()
            .to_string(),
        "start command cannot install packages"
    );
}

#[test]
fn newly_declared_top_level_build_json_edited_during_generation_triggers_conflict() {
    // P1-5: An existing ordinary JSON file under top-level `build/` (excluded from default
    // `jit_is_workspace_input`) that generation newly declares as an input MUST be snapshotted
    // before generation so concurrent edits trigger `conflict` instead of becoming the baseline.
    let (_tmp, ws, unit) = project();
    fs::create_dir_all(ws.root().join("build")).unwrap();
    let rates = ws.root().join("build/rates.json");
    fs::write(&rates, r#"{"rate":1}"#).unwrap();

    // Concurrent edit to `build/rates.json` during generation MUST fail closed with `conflict`.
    let calc_conflict = Calculator {
        extra_input: Some("build/rates.json"),
        edit: Some(rates.clone()),
        ..Default::default()
    };
    let pin = unit.capture(ws.root()).unwrap();
    assert_eq!(
        promote(&ws, &pin, &explicit(), &calc_conflict)
            .unwrap_err()
            .to_string(),
        "conflict"
    );

    // Without a concurrent edit, newly declaring existing `build/rates.json` succeeds cleanly.
    let calc_ok = Calculator {
        extra_input: Some("build/rates.json"),
        ..Default::default()
    };
    let pin2 = unit.capture(ws.root()).unwrap();
    let res = promote(&ws, &pin2, &explicit(), &calc_ok).unwrap();
    assert_eq!(res.action, "review");
}

#[test]
fn shell_command_observation_fake_clock_counting_builder_and_guards() {
    use pdd_runtime::code_jit::cache::Flight;

    let (tmp, ws, unit) = project();
    let pin = unit.capture(ws.root()).unwrap();
    let eff_rev = effective_revision(&ws, &pin).unwrap();
    // Anchor file mtime deterministically so fake clock `now` tests exact 29s vs 30s boundaries.
    let base_edit_secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs()
        .saturating_sub(120);
    let edit_time = std::time::UNIX_EPOCH + Duration::from_secs(base_edit_secs);
    for rel in [OWNER, "contract", "helper", "pdd.json"] {
        fs::File::options()
            .write(true)
            .open(ws.root().join(rel))
            .unwrap()
            .set_modified(edit_time)
            .unwrap();
    }

    let calc = Calculator::default();
    let make_opts = |run_id: &str| Options {
        run_id: Some(run_id.to_owned()),
        expected_revision: Some(eff_rev.clone()),
        ..Default::default()
    };

    // 1. Moves 1 and 2 (distinct IDs, even if identical user arguments) wait with 0 builds.
    let obs1 = observe_shell_command(
        &ws,
        &pin,
        &make_opts("shell:s1:action:a1"),
        base_edit_secs + 5,
    )
    .unwrap();
    assert_eq!(obs1.count, 1);
    assert_eq!(obs1.action, "wait");
    assert!(!obs1.flight_active);

    let obs2 = observe_shell_command(
        &ws,
        &pin,
        &make_opts("shell:s1:action:a2"),
        base_edit_secs + 10,
    )
    .unwrap();
    assert_eq!(obs2.count, 2);
    assert_eq!(obs2.action, "wait");

    // 2. Duplicate receipt delivery for action a2 must be idempotent (count stays 2).
    let dup = observe_shell_command(
        &ws,
        &pin,
        &make_opts("shell:s1:action:a2"),
        base_edit_secs + 15,
    )
    .unwrap();
    assert_eq!(dup.count, 2);
    assert_eq!(dup.action, "wait");

    // 3. Move 3 at 29 quiet seconds (< 30s): count reaches 3, STILL waits with 0 builds!
    let obs3_early = observe_shell_command(
        &ws,
        &pin,
        &make_opts("shell:s1:action:a3"),
        base_edit_secs + 29,
    )
    .unwrap();
    assert_eq!(obs3_early.count, 3);
    assert_eq!(obs3_early.action, "wait");
    assert_eq!(calc.calls.load(Ordering::SeqCst), 0);

    // 4. Opt-outs (jit.auto_generate=false, consumer/CI, excluded, cap=0) skip building even at >=30s.
    for mut blocked_opts in [
        Options {
            disabled: true,
            ..make_opts("shell:s1:action:a3")
        },
        Options {
            consumer: true,
            ..make_opts("shell:s1:action:a3")
        },
        Options {
            cap: Some(0),
            ..make_opts("shell:s1:action:a3")
        },
    ] {
        blocked_opts.expected_revision = Some(eff_rev.clone());
        let g = observe_shell_command(&ws, &pin, &blocked_opts, base_edit_secs + 30).unwrap();
        assert_eq!(g.action, "skip");
        assert_eq!(g.count, 3);
    }
    let excl = observe_shell_command(
        &ws,
        &pin,
        &Options {
            excluded: true,
            ..make_opts("shell:s1:action:a-excl")
        },
        base_edit_secs + 30,
    )
    .unwrap();
    assert_eq!(excl.action, "skip");
    assert_eq!(status(&ws, &pin).unwrap()["count"], 3);

    // 5. Move 4 at 30 quiet seconds (>= 30s) with spend cap 1: triggers "build" once!
    let mut build_opts = make_opts("shell:s1:action:a4");
    build_opts.cap = Some(1);
    let obs4 = observe_shell_command(&ws, &pin, &build_opts, base_edit_secs + 30).unwrap();
    assert_eq!(obs4.count, 4);
    assert_eq!(obs4.action, "build");
    assert!(!obs4.flight_active);

    // 6. While an active flight lock is held, Move 5 updates frequency synchronously without blocking
    //    and reports `flight_active == true` so no duplicate build is spawned!
    let langs = pdd_runtime::code_jit::language::detect_project_languages(
        ws.root(),
        Some(OWNER),
        pin.unit().owned(),
    )
    .unwrap();
    let lkey: Vec<&str> = langs.iter().map(|l| l.label()).collect();
    let bound = ws.binding(OWNER).ok();
    let flight_key = hex::encode(sha2::Digest::finalize({
        let mut h = <sha2::Sha256 as sha2::Digest>::new();
        sha2::Digest::update(
            &mut h,
            serde_json::to_vec(&(
                &eff_rev,
                false,
                &Option::<String>::None,
                &Option::<String>::None,
                bound,
                &lkey,
            ))
            .unwrap(),
        );
        h
    }));
    let held_flight = Flight::acquire(&ws, &flight_key).unwrap();
    let obs5 = observe_shell_command(
        &ws,
        &pin,
        &make_opts("shell:s1:action:a5"),
        base_edit_secs + 31,
    )
    .unwrap();
    assert_eq!(obs5.count, 5);
    assert_eq!(obs5.action, "build");
    assert!(
        obs5.flight_active,
        "must detect in-flight lock without blocking and suppress duplicate spawn"
    );
    drop(held_flight);

    // 7. Execute the actual background promote_at at t = base_edit_secs + 30 with the same run_id:
    //    runs builder ONCE, reserves spend cap 1, does not double-count, and lands TARGET!
    let promoted = promote_at(&ws, &pin, &build_opts, &calc, base_edit_secs + 30).unwrap();
    assert_eq!(promoted.action, "publish");
    assert_eq!(calc.calls.load(Ordering::SeqCst), 1);
    assert_eq!(status(&ws, &pin).unwrap()["count"], 5);

    // 8. Editing the prompt resets frequency count for the new revision; stale expected_revision
    //    from the old shell is rejected without crediting the edited revision.
    let mut unit2 = unit.clone();
    unit2.add_owned(TARGET.into());
    fs::write(ws.root().join(OWNER), "2\n").unwrap();
    let pin_edited = unit2.capture(ws.root()).unwrap();
    let edited_rev = effective_revision(&ws, &pin_edited).unwrap();
    assert_ne!(edited_rev, eff_rev);
    assert_eq!(status(&ws, &pin_edited).unwrap()["count"], 0);

    // Stale expected_revision (`eff_rev`) must skip and leave edited revision at 0.
    let stale_obs = observe_shell_command(
        &ws,
        &pin_edited,
        &Options {
            run_id: Some("shell:s1:action:late-from-old-rev".into()),
            expected_revision: Some(eff_rev.clone()),
            ..Default::default()
        },
        base_edit_secs + 200,
    )
    .unwrap();
    assert_eq!(stale_obs.action, "skip");
    assert_eq!(status(&ws, &pin_edited).unwrap()["count"], 0);

    // Fresh shell command on the new revision starts at count 1 and waits (spend cap 1 also holds!).
    let fresh_obs = observe_shell_command(
        &ws,
        &pin_edited,
        &Options {
            run_id: Some("shell:s2:action:b1".into()),
            expected_revision: Some(edited_rev.clone()),
            cap: Some(1),
            ..Default::default()
        },
        base_edit_secs + 200,
    )
    .unwrap();
    assert_eq!(fresh_obs.count, 1);
    assert_eq!(fresh_obs.action, "skip", "reserved spend cap 1 must hold");

    // 9. Unapproved workspace on an eligible prompt-only repo refuses observation & never builds.
    let (_tmp_unapp, ws_unapp, unit_unapp) = project();
    let unapproved = Workspace::at(
        ws_unapp.root(),
        &tmp.path().join("unapproved-home"),
        Default::default(),
    )
    .unwrap();
    let pin_unapp = unit_unapp.capture(ws_unapp.root()).unwrap();
    let rev_unapp = effective_revision(&unapproved, &pin_unapp).unwrap();
    let err = observe_shell_command(
        &unapproved,
        &pin_unapp,
        &Options {
            run_id: Some("shell:s3:action:c1".into()),
            expected_revision: Some(rev_unapp),
            ..Default::default()
        },
        base_edit_secs + 200,
    )
    .unwrap_err();
    assert_eq!(err.to_string(), "workspace approval required");
    assert_eq!(status(&unapproved, &pin_unapp).unwrap()["count"], 0);
    assert_eq!(calc.calls.load(Ordering::SeqCst), 1);
}
