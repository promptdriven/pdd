//! Integration tests for `pdd test --stale`, unborn-repo `--affected` conservative
//! fallback, scenario-only content-hash staleness, and `pdd test --screen ... --json`
//! structured JSON error output.

use serde_json::{json, Value};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::tempdir;

fn pdd_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_pdd"))
}

fn git(dir: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(dir)
        .output()
        .expect("git");
    assert!(
        out.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn run_pdd(
    cwd: &Path,
    home: &Path,
    args: &[&str],
    extra_env: &[(&str, &str)],
) -> (i32, String, String) {
    let mut cmd = Command::new(pdd_bin());
    cmd.args(args)
        .current_dir(cwd)
        .env("HOME", home)
        .env("XDG_CONFIG_HOME", home.join(".config"))
        .env("XDG_STATE_HOME", home.join(".local/state"))
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_TELEMETRY", "0");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("run pdd");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn write_file(root: &Path, rel: &str, contents: &str) {
    let p = root.join(rel);
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(p, contents).unwrap();
}

#[test]
fn affected_on_unborn_repo_falls_back_to_all_stories_and_invalid_explicit_base_still_exits_2() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = repo.path();
    git(root, &["init", "-q"]);
    write_file(
        root,
        "prompts/app.prompt.md",
        "# App\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| run | `{}` | `{ ok: bool }` |\n",
    );
    write_file(
        root,
        "user_stories/alpha.md",
        "# Alpha\n\n## Acceptance criteria\n\n1. Returns ok.\n",
    );
    write_file(
        root,
        "tests/alpha.json",
        r#"{"entry_path":"prompts/app.prompt.md","steps":[{"id":"s1","op":"run","input":{},"checks":{"1":[["result","/ok","=",true]]}}]}"#,
    );

    // Unborn repo (0 commits): --affected --files MUST NOT silently return empty selection!
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--affected", "--files", "--json"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let doc: Value = serde_json::from_str(&out).unwrap_or_else(|e| panic!("{e}\n{out}"));
    assert_eq!(doc["affected_stories"], json!(["user_stories/alpha.md"]));
    assert_eq!(doc["affected_tests"], json!(["tests/alpha.json"]));
    assert!(
        doc["fallback_reason"]
            .as_str()
            .is_some_and(|s| s.contains("unborn") || s.contains("commit base")),
        "expected explicit fallback_reason: {doc}"
    );

    // Text preview also prints the fallback note and target.
    let (tcode, tout, terr) = run_pdd(root, home.path(), &["test", "--affected", "--files"], &[]);
    assert_eq!(tcode, 0, "stdout={tout}\nstderr={terr}");
    assert!(tout.contains("Note:"), "{tout}");
    assert!(tout.contains("user_stories/alpha.md"), "{tout}");

    // Explicit invalid --base ref STILL fails closed with exit 2.
    let (bcode, _, berr) = run_pdd(
        root,
        home.path(),
        &["test", "--affected", "--base", "no-such-ref", "--files"],
        &[],
    );
    assert_eq!(bcode, 2, "stderr={berr}");

    // After committing cleanly with 0 working-tree edits, --affected --files returns a genuine empty selection.
    git(root, &["config", "user.email", "test@example.com"]);
    git(root, &["config", "user.name", "Test"]);
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "initial"]);
    let (ccode, cout, cerr) = run_pdd(
        root,
        home.path(),
        &["test", "--affected", "--files", "--json"],
        &[],
    );
    assert_eq!(ccode, 0, "stdout={cout}\nstderr={cerr}");
    let cdoc: Value = serde_json::from_str(&cout).unwrap();
    assert_eq!(cdoc["affected_tests"], json!([]));
    assert!(cdoc.get("fallback_reason").is_none(), "{cdoc}");
}

#[test]
fn screen_compare_json_emits_structured_json_error_on_missing_browser_or_invalid_url() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = repo.path();
    write_file(
        root,
        "views/a.ui.svg",
        r##"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 320 200"><rect width="320" height="200" fill="#ffffff"/><text x="10" y="24">Hi</text></svg>"##,
    );

    // 1. Missing Chrome executable -> exit 5 + structured JSON on stdout (not bare stderr).
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &[
            "test",
            "--screen",
            "http://127.0.0.1:4173",
            "--drawing",
            "views/a.ui.svg",
            "--json",
        ],
        &[("PDD_CHROME_PATH", "/nonexistent/pdd-missing-chrome-bin")],
    );
    assert_eq!(code, 5, "stdout={out}\nstderr={err}");
    let doc: Value = serde_json::from_str(&out).unwrap_or_else(|e| {
        panic!("expected structured JSON on stdout: {e}\nstdout={out}\nstderr={err}")
    });
    assert_eq!(doc["ok"], json!(false));
    assert_eq!(doc["passed"], json!(false));
    assert_eq!(doc["exit_code"], json!(5));
    assert_eq!(doc["error"]["code"], json!("browser-unavailable"));
    assert_eq!(doc["error"]["phase"], json!("browser-discovery"));
    assert_eq!(doc["browser_available"], json!(false));

    // 2. Invalid URL -> exit 2 + structured JSON on stdout.
    let (code2, out2, err2) = run_pdd(
        root,
        home.path(),
        &[
            "test",
            "--screen",
            "file:///etc/passwd",
            "--drawing",
            "views/a.ui.svg",
            "--json",
        ],
        &[],
    );
    assert_eq!(code2, 2, "stdout={out2}\nstderr={err2}");
    let doc2: Value = serde_json::from_str(&out2).unwrap_or_else(|e| {
        panic!("expected structured JSON on stdout: {e}\nstdout={out2}\nstderr={err2}")
    });
    assert_eq!(doc2["ok"], json!(false));
    assert_eq!(doc2["exit_code"], json!(2));
    assert_eq!(doc2["error"]["code"], json!("invalid-screen-input"));
}

#[test]
fn test_stale_tracks_scenario_content_hashes_and_runs_only_outstanding_stories() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = repo.path();
    git(root, &["init", "-q"]);
    git(root, &["config", "user.email", "test@example.com"]);
    git(root, &["config", "user.name", "Test"]);

    write_file(
        root,
        "app_a.py",
        "# Prompt: prompts/a.prompt.md\nimport sys\nprint(sys.argv[1] if len(sys.argv) > 1 else '')\n",
    );
    write_file(
        root,
        "app_b.py",
        "# Prompt: prompts/b.prompt.md\nimport sys\nprint(sys.argv[1] if len(sys.argv) > 1 else '')\n",
    );
    write_file(
        root,
        "pdd.json",
        r#"{
  "code": {
    "entries": {
      "prompts/a.prompt.md": { "kind": "cli", "command": "python3 app_a.py" },
      "prompts/b.prompt.md": { "kind": "cli", "command": "python3 app_b.py" }
    }
  }
}"#,
    );
    write_file(root, "prompts/a.prompt.md", "# A\n\nEcho arg 1.\n");
    write_file(root, "prompts/b.prompt.md", "# B\n\nEcho arg 1.\n");
    write_file(
        root,
        "user_stories/a.md",
        "# Story A\n\n## Acceptance criteria\n\n1. Echoes arg.\n",
    );
    write_file(
        root,
        "user_stories/b.md",
        "# Story B\n\n## Acceptance criteria\n\n1. Echoes arg.\n",
    );
    let make_scenario = |prompt: &str, _story: &str, word: &str| {
        json!({
            "entry_path": prompt,
            "steps": [{
                "id": "one",
                "op": "main",
                "input": { "argv": [word] },
                "checks": {
                    "1": [
                        ["result", "/stdout", "=", format!("{word}\n")],
                        ["result", "/exit_code", "=", 0]
                    ]
                }
            }]
        })
        .to_string()
    };
    write_file(
        root,
        "tests/a.json",
        &make_scenario("prompts/a.prompt.md", "user_stories/a.md", "alpha"),
    );
    write_file(
        root,
        "tests/b.json",
        &make_scenario("prompts/b.prompt.md", "user_stories/b.md", "beta"),
    );

    // 1. Before any run, both Stories are outstanding.
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "--files", "--json"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let pre: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(pre["total_stories"], json!(2));
    assert_eq!(pre["proved_stories"], json!(0));
    assert_eq!(pre["outstanding_stories"], json!(2));

    // 2. Run --stale --target code -> proves both and writes records with scenario hashes.
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "--json"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");

    // 3. Re-running --stale --files reports 2 of 2 proved, 0 outstanding.
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "--files", "--json"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let clean: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(clean["total_stories"], json!(2));
    assert_eq!(clean["proved_stories"], json!(2));
    assert_eq!(clean["outstanding_stories"], json!(0));

    // 4. Edit ONLY tests/b.json (leaving prompts/b.prompt.md, user_stories/b.md, app_b.py unchanged).
    write_file(
        root,
        "tests/b.json",
        &make_scenario("prompts/b.prompt.md", "user_stories/b.md", "beta-v2"),
    );

    // `pdd status --json` flags `scenario` staleness for prompts/b.prompt.md ONLY.
    let (scode, sout, serr) = run_pdd(root, home.path(), &["status", "--json"], &[]);
    assert_eq!(scode, 0, "stdout={sout}\nstderr={serr}");
    let status_doc: Value = serde_json::from_str(&sout).unwrap();
    let staleness = status_doc["staleness"].as_array().unwrap();
    assert_eq!(staleness.len(), 1, "{staleness:?}");
    assert_eq!(staleness[0]["prompt"], json!("prompts/b.prompt.md"));
    assert_eq!(staleness[0]["kind"], json!("scenario"));
    assert_eq!(staleness[0]["paths"], json!(["tests/b.json"]));

    // `pdd test --target code --stale --files --json` selects ONLY Story B.
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "--files", "--json"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let mid: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(mid["proved_stories"], json!(1));
    assert_eq!(mid["outstanding_stories"], json!(1));
    assert_eq!(mid["stale_tests"], json!(["tests/b.json"]));

    // Running `pdd test --target code --stale` executes ONLY Story B and refreshes its record.
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "--json"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let run_doc: Value = serde_json::from_str(&out).unwrap();
    let ran_stories = run_doc["stories"].as_array().unwrap();
    assert_eq!(
        ran_stories.len(),
        1,
        "expected only 1 stale Story to run: {run_doc}"
    );

    // Now all 2 of 2 are proved again, and `pdd test --stale` exits 0 with 0 outstanding!
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    assert!(
        out.contains("All 2 of 2 Story(s) already proved; 0 outstanding"),
        "{out}"
    );

    // Incompatible flags with --stale fail closed with exit 2.
    let (bad_code, _, _) = run_pdd(root, home.path(), &["test", "--stale", "--affected"], &[]);
    assert_eq!(bad_code, 2);
}

fn make_cli_project(root: &Path) {
    git(root, &["init", "-q"]);
    git(root, &["config", "user.email", "test@example.com"]);
    git(root, &["config", "user.name", "Test"]);
    write_file(
        root,
        "pdd.json",
        r#"{
  "code": {
    "commands": {
      "prompts/a.prompt.md": ["python3", "app_a.py"],
      "prompts/b.prompt.md": ["python3", "app_b.py"]
    }
  }
}"#,
    );
    write_file(
        root,
        "app_a.py",
        "# Prompt: prompts/a.prompt.md\nimport sys\nprint(sys.argv[1] if len(sys.argv) > 1 else '')\n",
    );
    write_file(
        root,
        "app_b.py",
        "# Prompt: prompts/b.prompt.md\nimport sys\nprint(sys.argv[1] if len(sys.argv) > 1 else '')\n",
    );
    write_file(
        root,
        "prompts/shared.prompt.md",
        "# Shared Helper\n\nShared formatting rules v1.\n",
    );
    write_file(
        root,
        "prompts/a.prompt.md",
        "# App A\n\n## Dependencies\n\n- [Shared](shared.prompt.md)\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| main | `{ argv }` | `{ stdout, exit_code }` |\n",
    );
    write_file(
        root,
        "prompts/b.prompt.md",
        "# App B\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| main | `{ argv }` | `{ stdout, exit_code }` |\n",
    );
    write_file(
        root,
        "user_stories/a.md",
        "# Story A\n\n## Acceptance criteria\n\n1. Echoes arg.\n",
    );
    write_file(
        root,
        "user_stories/a2.md",
        "# Story A2\n\n## Acceptance criteria\n\n1. Echoes second arg.\n",
    );
    write_file(
        root,
        "user_stories/b.md",
        "# Story B\n\n## Acceptance criteria\n\n1. Echoes arg.\n",
    );
    let make_scenario = |prompt: &str, word: &str| {
        json!({
            "entry_path": prompt,
            "steps": [{
                "id": "one",
                "op": "main",
                "input": { "argv": [word] },
                "checks": {
                    "1": [
                        ["result", "/stdout", "=", format!("{word}\n")],
                        ["result", "/exit_code", "=", 0]
                    ]
                }
            }]
        })
        .to_string()
    };
    write_file(
        root,
        "tests/a.json",
        &make_scenario("prompts/a.prompt.md", "alpha"),
    );
    write_file(
        root,
        "tests/a2.json",
        &make_scenario("prompts/a.prompt.md", "alpha2"),
    );
    write_file(
        root,
        "tests/b.json",
        &make_scenario("prompts/b.prompt.md", "beta"),
    );
}

#[test]
fn test_stale_strict_both_failures_dependencies_untested_operands_siblings_and_guards() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = repo.path();
    make_cli_project(root);

    // 1. Run `--stale --target code --json` to prove all 3 Stories and verify JSON execution
    //    includes `total_stories`, `proved_stories`, `outstanding_stories`.
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "--json"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let exec_doc: Value = serde_json::from_str(&out).unwrap_or_else(|e| panic!("{e}\n{out}"));
    assert_eq!(exec_doc["total_stories"], json!(3), "{exec_doc}");
    assert_eq!(exec_doc["proved_stories"], json!(0), "{exec_doc}");
    assert_eq!(exec_doc["outstanding_stories"], json!(3), "{exec_doc}");

    // 2. Separate current `code` + `prompt` snapshots MUST NOT satisfy `--stale --target both`!
    //    Inject a current `prompt_verification` (scope "prompt") alongside `code_verification`
    //    (scope "code") in `.pdd/records/prompts/b.json`.
    let rec_b_path = root.join(".pdd/records/prompts/b.json");
    let mut rec_b: Value = serde_json::from_str(&fs::read_to_string(&rec_b_path).unwrap()).unwrap();
    let mut prompt_snap = rec_b["code_verification"].clone();
    prompt_snap["verification_scope"] = json!("prompt");
    prompt_snap["code_files"] = json!({});
    prompt_snap.as_object_mut().unwrap().remove("unowned_code");
    rec_b["prompt_verification"] = prompt_snap;
    fs::write(&rec_b_path, serde_json::to_string_pretty(&rec_b).unwrap()).unwrap();

    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &[
            "test", "--target", "both", "--stale", "--files", "--json", "b",
        ],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let both_doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        both_doc["outstanding_stories"],
        json!(1),
        "separate code + prompt snapshots must NOT satisfy --target both: {both_doc}"
    );

    // Upgrade both snapshots to `verification_scope: "both"` -> now `--stale --target both` sees 0 outstanding!
    rec_b["code_verification"]["verification_scope"] = json!("both");
    rec_b["prompt_verification"]["verification_scope"] = json!("both");
    fs::write(&rec_b_path, serde_json::to_string_pretty(&rec_b).unwrap()).unwrap();
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &[
            "test", "--target", "both", "--stale", "--files", "--json", "b",
        ],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let both_ok: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(both_ok["outstanding_stories"], json!(0), "{both_ok}");

    // 3. Legacy record without `scenarios` causes ZERO `scenario` staleness in `pdd status --json`,
    //    while `--stale --files --json` gives an honest reason.
    let mut legacy_b = rec_b.clone();
    legacy_b["code_verification"]
        .as_object_mut()
        .unwrap()
        .remove("scenarios");
    legacy_b["prompt_verification"]
        .as_object_mut()
        .unwrap()
        .remove("scenarios");
    fs::write(
        &rec_b_path,
        serde_json::to_string_pretty(&legacy_b).unwrap(),
    )
    .unwrap();
    let (scode, sout, serr) = run_pdd(root, home.path(), &["status", "--json"], &[]);
    assert_eq!(scode, 0, "stdout={sout}\nstderr={serr}");
    let status_doc: Value = serde_json::from_str(&sout).unwrap();
    assert!(
        !status_doc["staleness"]
            .as_array()
            .unwrap()
            .iter()
            .any(|w| w["kind"] == "scenario"),
        "legacy record without scenarios must not cause false scenario staleness: {status_doc}"
    );
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &[
            "test", "--target", "code", "--stale", "--files", "--json", "b",
        ],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let leg_doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(leg_doc["outstanding_stories"], json!(1), "{leg_doc}");
    assert!(
        leg_doc
            .to_string()
            .contains("legacy verification record lacks scenario hashes"),
        "{leg_doc}"
    );
    // Restore current record for b.
    fs::write(&rec_b_path, serde_json::to_string_pretty(&rec_b).unwrap()).unwrap();

    // 4. Editing a transitive dependency prompt (`prompts/shared.prompt.md`) marks Story A/A2 stale!
    write_file(
        root,
        "prompts/shared.prompt.md",
        "# Shared Helper\n\nShared formatting rules v2.\n",
    );
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "--files", "--json"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let dep_doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        dep_doc["outstanding_stories"],
        json!(2),
        "editing dependency prompt must mark dependent Stories A & A2 stale: {dep_doc}"
    );
    assert!(
        dep_doc.to_string().contains("dependency prompt"),
        "{dep_doc}"
    );
    // Re-prove A & A2 cleanly.
    let (code, _, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale"],
        &[],
    );
    assert_eq!(code, 0, "stderr={err}");

    // 5. Editing `pdd.json` or adding unowned code marks code-tracked Stories stale!
    write_file(root, "helper_unowned.py", "X = 1\n");
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "--files", "--json"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let unowned_doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        unowned_doc["outstanding_stories"],
        json!(3),
        "adding unowned code must mark code-tracked Stories stale: {unowned_doc}"
    );
    fs::remove_file(root.join("helper_unowned.py")).unwrap();

    // 6. Sibling Story expansion: edit `tests/a2.json`, then run `--stale --target code a`.
    //    It MUST expand to include sibling `a2` so `prompts/a.prompt.md` refreshes cleanly to 0!
    write_file(
        root,
        "tests/a2.json",
        &json!({
            "entry_path": "prompts/a.prompt.md",
            "steps": [{
                "id": "one",
                "op": "main",
                "input": { "argv": ["alpha2-v2"] },
                "checks": {
                    "1": [
                        ["result", "/stdout", "=", "alpha2-v2\n"],
                        ["result", "/exit_code", "=", 0]
                    ]
                }
            }]
        })
        .to_string(),
    );
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "a"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "--files", "--json"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let post_sib: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        post_sib["outstanding_stories"],
        json!(0),
        "sibling expansion must refresh shared prompt record to 0 outstanding: {post_sib}"
    );

    // 7. Later failed run with unchanged inputs writes `.pdd/cache/verification-failures.json`
    //    and makes `--stale` treat the Story as outstanding until a subsequent pass clears it.
    //    (Simulate by running a failing command via a short env-controlled failure in `app_b.py`
    //    WITHOUT changing file contents — e.g. via `PDD_FAIL_B=1`!)
    write_file(
        root,
        "app_b.py",
        "# Prompt: prompts/b.prompt.md\nimport os, sys\nif os.environ.get('PDD_FAIL_B') == '1':\n    sys.exit(1)\nprint(sys.argv[1] if len(sys.argv) > 1 else '')\n",
    );
    // First prove with the new app_b.py.
    let (code, _, err) = run_pdd(root, home.path(), &["test", "--target", "code", "b"], &[]);
    assert_eq!(code, 0, "stderr={err}");
    // Now fail with IDENTICAL file contents using env var!
    let (fcode, _, _) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "b"],
        &[("PDD_FAIL_B", "1")],
    );
    assert_eq!(fcode, 1, "expected failing run");
    assert!(
        root.join(".pdd/cache/verification-failures.json").is_file(),
        "failure cache must be written when an already-recorded prompt fails"
    );
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &[
            "test", "--target", "code", "--stale", "--files", "--json", "b",
        ],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let fail_doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        fail_doc["outstanding_stories"],
        json!(1),
        "unchanged-input failure must make --stale treat Story as outstanding: {fail_doc}"
    );
    // Subsequent pass clears the failure!
    let (code, _, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "b"],
        &[],
    );
    assert_eq!(code, 0, "stderr={err}");
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &[
            "test", "--target", "code", "--stale", "--files", "--json", "b",
        ],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let cleared_doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        cleared_doc["outstanding_stories"],
        json!(0),
        "{cleared_doc}"
    );

    // 8. Invoking `--stale` from a subdirectory resolves relative paths and works cleanly!
    let sub = root.join("user_stories");
    let (code, out, err) = run_pdd(
        &sub,
        home.path(),
        &[
            "test", "--target", "code", "--stale", "--files", "--json", "b.md",
        ],
        &[],
    );
    assert_eq!(code, 0, "subdir stdout={out}\nstderr={err}");
    let sub_doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(sub_doc["total_stories"], json!(1), "{sub_doc}");
    assert_eq!(sub_doc["proved_stories"], json!(1), "{sub_doc}");

    // 9. Unknown operand mixed with valid operand MUST exit 2 (never silently drop unknown!),
    //    and emit valid JSON error when `--json` is passed.
    let (ucode, uout, uerr) = run_pdd(
        root,
        home.path(),
        &[
            "test",
            "--target",
            "code",
            "--stale",
            "--json",
            "b",
            "unknown-story",
        ],
        &[],
    );
    assert_eq!(ucode, 2, "stdout={uout}\nstderr={uerr}");
    let udoc: Value = serde_json::from_str(&uout).unwrap_or_else(|e| panic!("{e}\n{uout}"));
    assert_eq!(udoc["ok"], json!(false));
    assert!(uout.contains("unknown-story"), "{uout}");

    // 10. Untested Story (or Story whose last scenario was deleted) is counted as outstanding
    //     and non-preview `--stale` exits 1 (NEVER exits 0 "all proved"!).
    write_file(
        root,
        "user_stories/untested.md",
        "# Untested\n\n## Acceptance criteria\n\n1. Never tested yet.\n",
    );
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "--files", "--json"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let unt_doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(unt_doc["outstanding_stories"], json!(1), "{unt_doc}");
    assert!(
        unt_doc.to_string().contains("user_stories/untested.md"),
        "{unt_doc}"
    );
    let (exec_code, exec_out, _) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "--json"],
        &[],
    );
    assert_eq!(exec_code, 1, "untested Story must fail closed: {exec_out}");
    let exec_err_doc: Value = serde_json::from_str(&exec_out).unwrap();
    assert_eq!(exec_err_doc["error"]["code"], json!("untested-story"));
    fs::remove_file(root.join("user_stories/untested.md")).unwrap();

    // 11. Flag & guard checks BEFORE early exit (even when 0 Stories are outstanding!):
    //     - `--stale --live-local` -> exit 2
    //     - `--stale --scenario-only` -> exit 2
    //     - `--stale --target code --no-jit` / `--interpreter-only` -> exit 1 (`blocked: forced`)
    let (c_ll, _, _) = run_pdd(root, home.path(), &["test", "--stale", "--live-local"], &[]);
    assert_eq!(c_ll, 2, "--stale --live-local must exit 2");
    let (c_so, _, _) = run_pdd(
        root,
        home.path(),
        &["test", "--stale", "--scenario-only"],
        &[],
    );
    assert_eq!(c_so, 2, "--stale --scenario-only must exit 2");
    let (c_nj, out_nj, err_nj) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "--no-jit", "--json"],
        &[],
    );
    assert_eq!(c_nj, 1, "stdout={out_nj}\nstderr={err_nj}");
    assert!(err_nj.contains("blocked: forced"), "{err_nj}");
    let (c_io, _, err_io) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "--interpreter-only"],
        &[],
    );
    assert_eq!(c_io, 1, "stderr={err_io}");
    assert!(err_io.contains("blocked: forced"), "{err_io}");

    // 12. Unnamed `--stale` preserves `exclude_fixture_projects` (ignores `test/fixtures/`
    //     both in preview AND when executing stale Stories so records still save cleanly!).
    write_file(
        root,
        "test/fixtures/demo/user_stories/fx.md",
        "# Fixture Story\n\n## Acceptance criteria\n\n1. Ignored.\n",
    );
    write_file(
        root,
        "test/fixtures/demo/tests/fx.json",
        r#"{"entry_path":"prompts/b.prompt.md","steps":[{"id":"fx","op":"main","input":{"argv":["fx"]},"checks":{"1":[["result","/stdout","=","fx\n"],["result","/exit_code","=",0]]}}]}"#,
    );
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "--files", "--json"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let fx_doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        fx_doc["total_stories"],
        json!(3),
        "test/fixtures/ must stay excluded on unnamed --stale: {fx_doc}"
    );
    assert_eq!(fx_doc["outstanding_stories"], json!(0), "{fx_doc}");
    // Edit tests/b.json and execute unnamed `--stale --target code`: MUST still reach 0 outstanding
    // without dragging `test/fixtures/demo/tests/fx.json` into `b`'s required scenarios!
    write_file(
        root,
        "tests/b.json",
        r#"{"entry_path":"prompts/b.prompt.md","steps":[{"id":"one","op":"main","input":{"argv":["beta-fx"]},"checks":{"1":[["result","/stdout","=","beta-fx\n"],["result","/exit_code","=",0]]}}]}"#,
    );
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--stale", "--files", "--json"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let fx_post: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        fx_post["outstanding_stories"],
        json!(0),
        "unnamed --stale must preserve exclude_fixture_projects when saving records: {fx_post}"
    );

    // 13. `--stale --target both` on a `build/start` binding MUST refuse BEFORE early exit!
    write_file(
        root,
        "pdd.json",
        r#"{
  "code": {
    "entries": {
      "prompts/b.prompt.md": { "start": ["python3", "app_b.py"] }
    }
  }
}"#,
    );
    let (bs_code, bs_out, bs_err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "both", "--stale", "--json", "b"],
        &[],
    );
    assert_eq!(bs_code, 1, "stdout={bs_out}\nstderr={bs_err}");
    assert!(
        bs_err.contains("strict parity unavailable for build/start bindings"),
        "expected build/start refusal before early exit: stderr={bs_err}"
    );
}

#[test]
fn screen_json_never_leaks_credentials_and_routes_parser_and_flag_errors_to_json() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = repo.path();
    write_file(
        root,
        "views/a.ui.svg",
        r##"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 320 200"><rect width="320" height="200" fill="#fff"/></svg>"##,
    );

    // 1. URL with embedded credentials rejected by screen validation MUST NOT echo credentials!
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &[
            "test",
            "--screen",
            "https://alice:s3cr3t-pass@example.com/dashboard?token=xyz",
            "--drawing",
            "views/a.ui.svg",
            "--json",
        ],
        &[],
    );
    assert_ne!(code, 0, "stdout={out}\nstderr={err}");
    assert!(
        !out.contains("s3cr3t-pass") && !out.contains("alice"),
        "credentials MUST NEVER appear in stdout JSON: {out}"
    );
    assert!(
        !err.contains("s3cr3t-pass") && !err.contains("alice"),
        "credentials MUST NEVER appear in stderr: {err}"
    );
    let doc: Value = serde_json::from_str(out.trim())
        .unwrap_or_else(|e| panic!("expected single JSON object: {e}\nstdout={out}"));
    assert_eq!(doc["ok"], json!(false));
    assert!(
        doc["url"].is_null(),
        "rejected URL must be omitted/null: {doc}"
    );

    // 2. Missing `--screen` URL parser failure with `--json` emits ONE valid JSON document.
    let (pcode, pout, perr) = run_pdd(root, home.path(), &["test", "--screen", "--json"], &[]);
    assert_eq!(pcode, 2, "stdout={pout}\nstderr={perr}");
    let pdoc: Value = serde_json::from_str(pout.trim()).unwrap_or_else(|e| {
        panic!("expected single JSON object on parse failure: {e}\nstdout={pout}")
    });
    assert_eq!(pdoc["ok"], json!(false));
    assert_eq!(pdoc["exit_code"], json!(2));

    // 3. Early flag conflict (`--screen ... --base main --json` without `--affected`) emits ONE JSON doc.
    let (fcode, fout, ferr) = run_pdd(
        root,
        home.path(),
        &[
            "test",
            "--screen",
            "http://127.0.0.1:1",
            "--drawing",
            "views/a.ui.svg",
            "--base",
            "main",
            "--json",
        ],
        &[],
    );
    assert_eq!(fcode, 2, "stdout={fout}\nstderr={ferr}");
    let fdoc: Value = serde_json::from_str(fout.trim()).unwrap_or_else(|e| {
        panic!("expected single JSON object on flag conflict: {e}\nstdout={fout}")
    });
    assert_eq!(fdoc["ok"], json!(false));
    assert_eq!(fdoc["exit_code"], json!(2));
}

#[test]
fn affected_preserves_non_unborn_git_errors_and_carries_fallback_reason_into_json_execution() {
    let repo = tempdir().unwrap();
    let home = tempdir().unwrap();
    let root = repo.path();
    git(root, &["init", "-q"]);
    write_file(
        root,
        "pdd.json",
        r#"{"code":{"commands":{"prompts/app.prompt.md":["python3","app.py"]}}}"#,
    );
    write_file(
        root,
        "app.py",
        "# Prompt: prompts/app.prompt.md\nprint('ok')\n",
    );
    write_file(
        root,
        "prompts/app.prompt.md",
        "# App\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| main | `{}` | `{ stdout, exit_code }` |\n",
    );
    write_file(
        root,
        "user_stories/alpha.md",
        "# Alpha\n\n## Acceptance criteria\n\n1. Prints ok.\n",
    );
    write_file(
        root,
        "tests/alpha.json",
        r#"{"entry_path":"prompts/app.prompt.md","steps":[{"id":"s1","op":"main","input":{"argv":[]},"checks":{"1":[["result","/stdout","=","ok\n"],["result","/exit_code","=",0]]}}]}"#,
    );

    // 1. Unborn repo `--target code --affected --json` (actual execution, not preview!) MUST
    //    carry `fallback_reason` in its JSON output and execute the Story.
    let (code, out, err) = run_pdd(
        root,
        home.path(),
        &["test", "--target", "code", "--affected", "--json"],
        &[],
    );
    assert_eq!(code, 0, "stdout={out}\nstderr={err}");
    let exec_doc: Value = serde_json::from_str(out.trim()).unwrap_or_else(|e| panic!("{e}\n{out}"));
    assert!(
        exec_doc["fallback_reason"]
            .as_str()
            .is_some_and(|s| s.contains("unborn") || s.contains("commit base")),
        "expected fallback_reason in --target code --affected --json execution: {exec_doc}"
    );

    // 2. Established repo whose HEAD points to a corrupt/missing commit object MUST fail closed
    //    with exit 2 (NOT misclassify an arbitrary Git failure as an unborn repository!).
    git(root, &["config", "user.email", "test@example.com"]);
    git(root, &["config", "user.name", "Test"]);
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "initial"]);
    // Corrupt HEAD AND local branch refs to a non-existent commit hash (NOT an unborn symbolic ref).
    let bad_hash = "deadbeefdeadbeefdeadbeefdeadbeefdeadbeef\n";
    fs::write(root.join(".git/HEAD"), bad_hash).unwrap();
    let heads_dir = root.join(".git/refs/heads");
    if let Ok(entries) = fs::read_dir(&heads_dir) {
        for entry in entries.flatten() {
            if entry.path().is_file() {
                fs::write(entry.path(), bad_hash).unwrap();
            }
        }
    }
    let (ecode, eout, eerr) = run_pdd(
        root,
        home.path(),
        &["test", "--affected", "--files", "--json"],
        &[],
    );
    assert_eq!(
        ecode, 2,
        "corrupt git HEAD must fail closed (not unborn fallback): stdout={eout}\nstderr={eerr}"
    );
    assert!(
        !eout.contains("unborn") && !eerr.contains("unborn"),
        "must not misreport corrupt git error as unborn HEAD: stdout={eout}\nstderr={eerr}"
    );
}
