use super::*;

#[test]
fn verification_records_require_every_story_for_a_shared_prompt() {
    let sb = sandbox();
    let project = tempdir().unwrap();
    let root = project.path();
    code_project(root, Some("python3 app.py"), |_| {});
    let second_story = "user_stories/discount.md";
    write_file(
        root,
        second_story,
        "# Discount\n\n## Acceptance criteria\n\n1. A result.\n",
    );
    let doc = fs::read_to_string(root.join("tests/demo.json")).unwrap();
    write_file(
        root,
        "tests/discount.json",
        &doc.replace("user_stories/demo.md", second_story),
    );
    let freshness_lock = root.join(".pdd/cache/verification-records.lock");
    let record = root.join(".pdd/records/prompts/app.json");

    assert_eq!(code_run(root, &sb, &["demo"]).0, 0);
    assert!(!record.exists());
    assert!(!freshness_lock.exists());

    assert_eq!(code_run(root, &sb, &[]).0, 0);
    let original = fs::read(&record).unwrap();
    for story in ["user_stories/demo.md", second_story] {
        let path = root.join(story);
        let contents = fs::read_to_string(&path).unwrap();
        fs::write(path, format!("{contents}\nReviewed the wording.\n")).unwrap();
    }
    assert_eq!(code_run(root, &sb, &["demo"]).0, 0);
    assert_eq!(fs::read(&record).unwrap(), original);
    let (code, out, err) = pdd(root, &sb, CLOSED, &["status", "--json"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(
        parse_json(&out)["staleness"][0]["paths"],
        json!(["user_stories/demo.md", second_story])
    );

    assert_eq!(code_run(root, &sb, &["demo", "discount"]).0, 0);
    let (_, out, _) = pdd(root, &sb, CLOSED, &["status", "--json"]);
    assert_eq!(parse_json(&out)["staleness"], json!([]));
}

#[test]
fn verification_records_keep_bare_test_fixture_discovery_when_saving() {
    let sb = sandbox();
    let project = tempdir().unwrap();
    let root = project.path();
    code_project(root, Some("python3 app.py"), |_| {});
    let fixture_story = "test/fixtures/calc/user_stories/fixture.md";
    write_file(
        root,
        fixture_story,
        "# Fixture\n\n## Acceptance criteria\n\n1. A result.\n",
    );
    let doc = fs::read_to_string(root.join("tests/demo.json")).unwrap();
    write_file(
        root,
        "test/fixtures/calc/tests/fixture.json",
        &doc.replace("user_stories/demo.md", fixture_story),
    );
    assert_eq!(code_run(root, &sb, &[]).0, 0);
    let record =
        parse_json(&fs::read_to_string(root.join(".pdd/records/prompts/app.json")).unwrap());
    let stories = record["code_verification"]["stories"].as_object().unwrap();
    assert_eq!(stories.keys().collect::<Vec<_>>(), ["user_stories/demo.md"]);
    let (_, out, _) = pdd(root, &sb, CLOSED, &["status", "--json"]);
    assert_eq!(parse_json(&out)["staleness"], json!([]));
}

#[test]
fn verification_records_stay_stale_after_a_single_companion_or_skipped_step() {
    let sb = sandbox();
    let project = tempdir().unwrap();
    let root = project.path();
    code_project(root, Some("python3 app.py"), |_| {});
    let mut companion = parse_json(&fs::read_to_string(root.join("tests/demo.json")).unwrap());
    companion["steps"][0]["step_id"] = json!("extra");
    write_file(root, "tests/demo.extra.json", &companion.to_string());
    assert_eq!(code_run(root, &sb, &["demo"]).0, 0);
    let record = root.join(".pdd/records/prompts/app.json");
    let original = fs::read(&record).unwrap();

    write_file(root, "prompts/app.prompt.md", "# app\n\nUpdated prompt.\n");
    assert_eq!(code_run(root, &sb, &["tests/demo.extra.json"]).0, 0);
    assert_eq!(fs::read(&record).unwrap(), original);

    companion["steps"][0]["entry_path"] = json!("prompts/unconfigured.prompt.md");
    write_file(root, "prompts/unconfigured.prompt.md", "# Unconfigured\n");
    write_file(root, "tests/demo.extra.json", &companion.to_string());
    let (code, report, err) = code_run(root, &sb, &["demo"]);
    assert_eq!(code, 1, "{report}\n{err}");
    assert!(report["stories"][0]["steps"]
        .as_array()
        .unwrap()
        .iter()
        .any(|step| step["status"] == "not run"));
    assert_eq!(fs::read(&record).unwrap(), original);
    let (_, out, _) = pdd(root, &sb, CLOSED, &["status", "--json"]);
    assert_eq!(parse_json(&out)["staleness"][0]["kind"], "prompt");
}

#[test]
fn verification_records_follow_passes_and_worktree_changes() {
    let sb = sandbox();
    let project = tempdir().unwrap();
    let root = project.path();
    code_project(root, Some("python3 app.py"), |_| {});
    let prompt =
        "# app\n\nPrint the first argument, then stdin.\n\n[Words](../contracts/words.md#words)\n";
    write_file(root, "prompts/app.prompt.md", prompt);
    write_file(root, "contracts/words.md", "# Words\n");
    write_file(
        root,
        "owned.py",
        "# Prompt: prompts/app.prompt.md\nVALUE = 1\n",
    );
    write_file(
        root,
        "bound.py",
        "# Prompt: prompts/app.prompt.md\nVALUE = 1\n",
    );
    write_file(root, ".pdd/.gitignore", "*\n!/cards/\n!/cards/**\n");
    let record_path = root.join(".pdd/records/prompts/app.json");
    let status = || {
        let (code, out, err) = pdd(root, &sb, CLOSED, &["status", "--json"]);
        assert_eq!(code, 0, "{err}");
        parse_json(&out)["staleness"].clone()
    };
    assert_eq!(status(), json!([]));
    assert_eq!(code_run(root, &sb, &["demo"]).0, 0);
    let passed = fs::read_to_string(&record_path).unwrap();
    assert!(passed.ends_with('\n'));
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(
            fs::metadata(&record_path).unwrap().permissions().mode() & 0o777,
            0o644
        );
    }
    let record = parse_json(&passed);
    assert_eq!(record["schema_version"], 1);
    assert_eq!(record["prompt"], "prompts/app.prompt.md");
    assert_eq!(record["code_verification"]["verification_scope"], "code");
    assert_eq!(
        record["code_verification"]["prompt_sha256"],
        pdd_runtime::client::auth::sha256_hex(prompt.as_bytes())
    );
    assert_eq!(status(), json!([]));
    for (path, contents) in [
        ("prompts/app.prompt.md", prompt),
        ("contracts/words.md", "# Words\n"),
        ("owned.py", "# Prompt: prompts/app.prompt.md\nVALUE = 1\n"),
    ] {
        write_file(root, path, &contents.replace('\n', "\r\n"));
    }
    assert_eq!(status(), json!([]));
    let (code, _, err) = pdd(root, &sb, CLOSED, &["test", "--files", "demo"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(fs::read_to_string(&record_path).unwrap(), passed);

    write_file(
        root,
        "prompts/app.prompt.md",
        &format!("{prompt}\nUpdated.\n"),
    );
    fs::rename(root.join("owned.py"), root.join("new.py")).unwrap();
    write_file(
        root,
        "bound.py",
        "# Prompt: prompts/app.prompt.md\nVALUE = 2\n",
    );
    write_file(root, "contracts/words.md", "# Words\nMore words.\n");
    let story = root.join("user_stories/demo.md");
    let original_story = fs::read_to_string(&story).unwrap();
    fs::write(
        &story,
        original_story.replace("A result.", "A checked result."),
    )
    .unwrap();
    let warnings = status();
    assert_eq!(
        warnings
            .as_array()
            .unwrap()
            .iter()
            .map(|w| w["kind"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["prompt", "code", "contract", "story"]
    );
    assert_eq!(
        warnings[1]["paths"],
        json!(["bound.py", "new.py", "owned.py"])
    );
    assert_eq!(warnings[2]["paths"], json!(["contracts/words.md"]));
    assert_eq!(warnings[3]["paths"], json!(["user_stories/demo.md"]));
    let (code, text, err) = pdd(root, &sb, CLOSED, &["status"]);
    assert_eq!(code, 0, "{err}");
    assert!(text.contains("prompt changed -> update code & re-run pdd test --target code"));
    assert!(text.contains("Story changed -> check tests"));

    fs::write(story, original_story).unwrap();
    write_file(root, "app.py", "print('wrong')\n");
    assert_ne!(code_run(root, &sb, &["demo"]).0, 0);
    assert_eq!(fs::read_to_string(&record_path).unwrap(), passed);
    write_file(root, "app.py", ECHO_APP);
    assert_eq!(code_run(root, &sb, &["demo"]).0, 0);
    assert_eq!(status(), json!([]));

    git(root, &["add", ".pdd/records/prompts/app.json"]);
    let ignored = Command::new("git")
        .args(["check-ignore", ".pdd/cache/example"])
        .current_dir(root)
        .status()
        .unwrap();
    assert!(ignored.success());
}

#[test]
fn verification_records_preserve_future_versions_and_conflicts() {
    let sb = sandbox();
    let project = tempdir().unwrap();
    let root = project.path();
    code_project(root, Some("python3 app.py"), |_| {});
    let path = ".pdd/records/prompts/app.json";
    for (original, warning) in [
        (
            r#"{"schema_version":2,"v2_snapshot":{"checks":[]}}"#,
            "newer schema version",
        ),
        (
            "<<<<<<< HEAD\n{}\n=======\n{}\n>>>>>>> other\n",
            "Git conflict markers",
        ),
    ] {
        write_file(root, path, original);
        let (code, _, err) = code_run(root, &sb, &["demo"]);
        assert_eq!(code, 0, "{err}");
        assert!(err.contains(warning), "{err}");
        assert_eq!(fs::read_to_string(root.join(path)).unwrap(), original);
    }
}

#[test]
fn verification_records_preserve_code_evidence_until_both_targets_pass() {
    let sb = sandbox();
    let project = tempdir().unwrap();
    let root = project.path();
    code_project(root, Some("python3 app.py"), |_| {});
    write_file(
        root,
        ".pdd/records/tests/demo.json",
        r#"{"schema_version":1}"#,
    );
    let (origin, _) = fake_runtime(|_| {
        (
            "passed".to_string(),
            json!({"samples": [{"sample": 1, "steps": [{"step_id": "one", "verdict": "passed", "checks": [
                {"step_id": "one", "criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "expected": "hello\n", "actual": "hello\n", "passed": true},
                {"step_id": "one", "criterion_id": "AC1", "target": "result", "path": "/exit_code", "op": "equals", "expected": 0, "actual": 0, "passed": true},
                {"step_id": "one", "criterion_id": "AC1", "target": "result", "path": "/stderr", "op": "equals", "expected": "", "actual": "", "passed": true}
            ]}]}]}),
        )
    });
    let record =
        || parse_json(&fs::read_to_string(root.join(".pdd/records/prompts/app.json")).unwrap());
    assert_eq!(code_run(root, &sb, &["demo"]).0, 0);
    let first = record();
    let prompt_text = "# app\n\nPrint the first argument, then stdin. Keep the newline.\n\n[Contract](../contracts/demo.md#output)\n";
    let contract_text = "# Output\n\nThe output keeps its newline.\n";
    write_file(root, "prompts/app.prompt.md", prompt_text);
    write_file(root, "contracts/demo.md", contract_text);
    let prompt_hash = pdd_runtime::client::auth::sha256_hex(prompt_text.as_bytes());
    let contract_hash = pdd_runtime::client::auth::sha256_hex(contract_text.as_bytes());
    let (code, out, err) = pdd(root, &sb, &origin, &["test", "demo", "--json"]);
    assert_eq!(code, 0, "{out}\n{err}");
    let prompt = record();
    assert_eq!(prompt["code_verification"], first["code_verification"]);
    assert_eq!(
        prompt["prompt_verification"]["verification_scope"], "prompt",
        "{out}\n{err}"
    );
    let hosted = &prompt["prompt_verification"];
    assert_eq!(hosted["prompt_sha256"], prompt_hash);
    assert_eq!(
        hosted["contracts"],
        json!({"contracts/demo.md": contract_hash})
    );
    assert_eq!(hosted["stories"], first["code_verification"]["stories"]);
    assert_eq!(hosted["code_files"], json!({}));
    let (_, out, _) = pdd(root, &sb, CLOSED, &["status", "--json"]);
    assert_eq!(parse_json(&out)["staleness"][0]["kind"], "prompt");

    let (code, out, err) = pdd(
        root,
        &sb,
        &origin,
        &["test", "--target", "both", "demo", "--fresh", "--json"],
    );
    assert_eq!(code, 0, "{out}\n{err}");
    let both = record();
    assert_eq!(both["code_verification"]["verification_scope"], "both");
    assert_eq!(both["prompt_verification"]["verification_scope"], "both");
    for field in ["prompt_sha256", "contracts", "stories"] {
        assert_eq!(both["prompt_verification"][field], hosted[field]);
        assert_eq!(both["code_verification"][field], hosted[field]);
    }
    assert_eq!(both["prompt_verification"]["code_files"], json!({}));
    let (_, out, _) = pdd(root, &sb, CLOSED, &["status", "--json"]);
    assert_eq!(parse_json(&out)["staleness"], json!([]));
}

/// #4139: the hosted interpreter's own measured values reach the comparison. A check the
/// interpreter calls passed, but whose measured `stdout` lost its newline, is a
/// disagreement, and a check it reports without a measurement is not judged.
#[test]
fn target_both_compares_what_the_interpreter_measured() {
    let sb = sandbox();
    let project = tempdir().unwrap();
    let root = project.path();
    code_project(root, Some("python3 app.py"), |_| {});
    let (origin, _) = fake_runtime(|_| {
        (
            "passed".to_string(),
            json!({"samples": [{"sample": 1, "steps": [{"step_id": "one", "verdict": "passed", "checks": [
                {"step_id": "one", "criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "expected": "hello\n", "actual": "hello", "passed": true},
                {"step_id": "one", "criterion_id": "AC1", "target": "result", "path": "/exit_code", "op": "equals", "expected": 0, "actual": 0, "passed": true},
                {"step_id": "one", "criterion_id": "AC1", "target": "result", "path": "/stderr", "op": "equals", "expected": "", "passed": true}
            ]}]}]}),
        )
    });
    let (code, out, err) = pdd(
        root,
        &sb,
        &origin,
        &["test", "--target", "both", "demo", "--fresh", "--json"],
    );
    assert_eq!(code, 1, "{out}\n{err}");
    let report = parse_json(&out);
    assert_eq!(
        report["summary"],
        json!({"compared": 2, "agree": 1, "disagree": 1, "not_compared": 1}),
        "{out}"
    );
    let checks = &report["stories"][0]["checks"];
    assert_eq!(checks[0]["path"], "/stdout");
    assert_eq!(checks[0]["group"], "disagree");
    assert_eq!(checks[0]["code"]["actual"], "hello\n");
    assert_eq!(checks[0]["interpreter"]["actual"], "hello");
    let unjudged = &report["stories"][0]["not_compared"][0];
    assert_eq!(unjudged["path"], "/stderr");
    assert_eq!(unjudged["side"], "interpreter");
    assert_eq!(unjudged["kind"], "unmeasured");
    assert!(
        !root.join(".pdd/records/prompts/app.json").exists()
            || parse_json(&fs::read_to_string(root.join(".pdd/records/prompts/app.json")).unwrap())
                ["prompt_verification"]["verification_scope"]
                != "both",
        "a disagreement must not save a both-target record"
    );
}

/// Two checks on one step, criterion and `/stdout` path: one `equals`, one `contains`.
fn equals_and_contains_on_stdout(root: &Path) {
    code_project(root, Some("python3 app.py"), |doc| {
        doc["steps"][0]["checks"] = json!([
            {"criterion_id":"AC1","target":"result","path":"/stdout","op":"equals","value":"hello\n"},
            {"criterion_id":"AC1","target":"result","path":"/stdout","op":"contains","value":"hell"}
        ]);
    });
}

/// #4271 review: each authored check is matched once. A second copy of the passing
/// `contains` result cannot stand in for the missing `equals` result.
#[test]
fn a_duplicate_contains_cannot_replace_equals_on_the_same_path() {
    let sb = sandbox();
    let project = tempdir().unwrap();
    let root = project.path();
    equals_and_contains_on_stdout(root);
    let (origin, _) = fake_runtime(|_| {
        let one = json!({"step_id":"one","criterion_id":"AC1","target":"result","path":"/stdout",
            "op":"contains","expected":"hell","actual":"hello\n","passed":true});
        (
            "passed".to_string(),
            json!({"samples":[{"sample":1,"steps":[
                {"step_id":"one","verdict":"passed","checks":[one,one]}
            ]}]}),
        )
    });
    let (code, out, err) = pdd(
        root,
        &sb,
        &origin,
        &["test", "--target", "both", "demo", "--fresh", "--json"],
    );
    let record = root.join(".pdd/records/prompts/app.json");
    if record.exists() {
        let report = parse_json(&fs::read_to_string(record).unwrap());
        assert_ne!(
            report["prompt_verification"]["verification_scope"], "both",
            "{out}"
        );
    }
    assert_eq!(code, 1, "{out}\n{err}");
}

/// Positive control for the test above: both distinct checks arrive and agree.
#[test]
fn equals_and_contains_on_the_same_path_both_agree() {
    let sb = sandbox();
    let project = tempdir().unwrap();
    let root = project.path();
    equals_and_contains_on_stdout(root);
    let (origin, _) = fake_runtime(|_| {
        (
            "passed".to_string(),
            json!({"samples":[{"sample":1,"steps":[
                {"step_id":"one","verdict":"passed","checks":[
                    {"step_id":"one","criterion_id":"AC1","target":"result","path":"/stdout",
                        "op":"equals","expected":"hello\n","actual":"hello\n","passed":true},
                    {"step_id":"one","criterion_id":"AC1","target":"result","path":"/stdout",
                        "op":"contains","expected":"hell","actual":"hello\n","passed":true}
                ]}
            ]}]}),
        )
    });
    let (code, out, err) = pdd(
        root,
        &sb,
        &origin,
        &["test", "--target", "both", "demo", "--fresh", "--json"],
    );
    assert_eq!(code, 0, "{out}\n{err}");
    let report = parse_json(&out);
    assert_eq!(
        report["summary"],
        json!({"compared": 2, "agree": 2, "disagree": 0, "not_compared": 0}),
        "{out}"
    );
    let record =
        parse_json(&fs::read_to_string(root.join(".pdd/records/prompts/app.json")).unwrap());
    assert_eq!(record["prompt_verification"]["verification_scope"], "both");
}

/// The criterion ID in the uploaded scenario. PDD replaces authored IDs such as `AC1`
/// before upload, so a real answer can only carry this one.
fn sent_id() -> String {
    pdd_core::scenario::criterion_content_id("A result.", "user_stories/demo.md")
}

/// One graded check on `/stdout`, as the hosted interpreter returns it.
fn on_stdout(op: &str, expected: Value, actual: &str, passed: bool) -> Value {
    json!({"criterion_id": sent_id(), "target": "result", "path": "/stdout", "op": op,
        "expected": expected, "actual": actual, "passed": passed})
}

/// The same check as a test author writes it.
fn authored(op: &str, value: Value) -> Value {
    json!({"criterion_id": sent_id(), "target": "result", "path": "/stdout", "op": op, "value": value})
}

/// The service returns only the first 256 characters of a longer string.
fn cut(text: &str) -> String {
    format!("{}…", text.chars().take(256).collect::<String>())
}

/// Runs `--target both` on one step whose code prints `argv` and a newline, and returns the
/// exit code, stdout and stderr. The authored criterion ID is already the uploaded one, so
/// only the behavior under test can block agreement.
fn review(argv: &str, checks: &[Value], graded: &[Value], flags: &[&str]) -> (i32, String, String) {
    let (sb, project) = (sandbox(), tempdir().unwrap());
    let root = project.path();
    let (mut checks, mut graded) = (checks.to_vec(), graded.to_vec());
    let mut exit = authored("equals", json!(0));
    exit["path"] = json!("/exit_code");
    checks.push(exit);
    graded.push(
        json!({"criterion_id": sent_id(), "target": "result", "path": "/exit_code",
        "op": "equals", "expected": 0, "actual": 0, "passed": true}),
    );
    code_project(root, Some("python3 app.py"), |doc| {
        doc["criteria"][0]["id"] = json!(sent_id());
        doc["steps"][0]["input"]["argv"] = json!([argv]);
        doc["steps"][0]["checks"] = json!(checks);
    });
    let origin = peer(json!([["one", graded]]));
    pdd(root, &sb, &origin, &[&BOTH[..], flags].concat())
}

/// `steps` pairs each step ID with its graded checks.
fn peer(steps: Value) -> String {
    let steps: Vec<Value> = steps
        .as_array()
        .unwrap()
        .iter()
        .map(|s| {
            let ok = s[1].as_array().unwrap().iter().all(|c| c["passed"] == json!(true));
            json!({"step_id": s[0], "verdict": if ok { "passed" } else { "failed" }, "checks": s[1]})
        })
        .collect();
    let ok = steps.iter().all(|s| s["verdict"] == json!("passed"));
    let report = json!({"samples": [{"sample": 1, "steps": steps}]});
    fake_runtime(move |_| {
        (
            (if ok { "passed" } else { "failed" }).to_string(),
            report.clone(),
        )
    })
    .0
}

const BOTH: [&str; 4] = ["test", "--target", "both", "demo"];

#[test]
fn review_1_authored_criterion_ids_pair_with_the_ids_that_were_sent() {
    let (sb, project) = (sandbox(), tempdir().unwrap());
    let root = project.path();
    // The same project as the positive control above, whose peer answers with "AC1".
    equals_and_contains_on_stdout(root);
    let origin = peer(json!([[
        "one",
        [
            on_stdout("equals", json!("hello\n"), "hello\n", true),
            on_stdout("contains", json!("hell"), "hello\n", true)
        ]
    ]]));
    let (code, out, err) = pdd(root, &sb, &origin, &[&BOTH[..], &["--fresh"]].concat());
    assert_eq!(code, 0, "{out}\n{err}");
}

#[test]
fn review_2_an_unchanged_passing_story_still_agrees_on_the_second_run() {
    let (sb, project) = (sandbox(), tempdir().unwrap());
    let root = project.path();
    code_project(root, Some("python3 app.py"), |doc| {
        doc["criteria"][0]["id"] = json!(sent_id());
        doc["steps"][0]["checks"] = json!([authored("equals", json!("hello\n"))]);
    });
    let origin = peer(json!([[
        "one",
        [on_stdout("equals", json!("hello\n"), "hello\n", true)]
    ]]));
    let (first, out, err) = pdd(root, &sb, &origin, &BOTH);
    assert_eq!(first, 0, "{out}\n{err}");
    let (second, out, err) = pdd(root, &sb, &origin, &BOTH);
    assert_eq!(second, 0, "{out}\n{err}");
}

#[test]
fn review_3a_a_long_value_that_agrees_is_not_a_disagreement() {
    let long = "x".repeat(300);
    let (code, out, err) = review(
        &long,
        &[authored("contains", json!("xxx"))],
        &[on_stdout("contains", json!("xxx"), &cut(&long), true)],
        &["--fresh"],
    );
    assert_eq!(code, 0, "{out}\n{err}");
}

#[test]
fn review_3b_a_long_literal_the_interpreter_failed_is_a_disagreement() {
    let long = "x".repeat(300);
    let literal = format!("{long}\n");
    let (code, out, err) = review(
        &long,
        &[authored("equals", json!(literal))],
        &[on_stdout(
            "equals",
            json!(cut(&literal)),
            "nothing\n",
            false,
        )],
        &["--fresh", "--json"],
    );
    assert_eq!(code, 1, "{out}\n{err}");
    let report = parse_json(&out);
    let check = &report["stories"][0]["checks"][0];
    assert_eq!(
        (&check["group"], &check["interpreter"]["status"]),
        (&json!("disagree"), &json!("failed")),
        "{out}"
    );
}

#[test]
fn review_3c_a_length_check_agrees() {
    let mut check = authored("at_least", json!(3));
    check["measure"] = json!("length");
    let mut graded = on_stdout("at_least", json!(3), "hello\n", true);
    graded["measure"] = json!("length");
    graded["measured"] = json!(6);
    let (code, out, err) = review("hello", &[check], &[graded], &["--fresh"]);
    assert_eq!(code, 0, "{out}\n{err}");
}

#[test]
fn review_4_the_text_report_prints_a_long_non_ascii_disagreement() {
    let (code, out, err) = review(
        &format!("{}{}", "a".repeat(150), "─".repeat(60)),
        &[authored("contains", json!("aaa"))],
        &[on_stdout("contains", json!("aaa"), "aaa\n", true)],
        &["--fresh"],
    );
    assert!(out.contains("1 disagree"), "exit {code}\n{out}\n{err}");
}

#[test]
fn review_5_a_failure_is_matched_by_its_operator() {
    // Both sides print "hello\n": `contains` passes and `equals` fails on both.
    let (code, out, err) = review(
        "hello",
        &[
            authored("contains", json!("hello")),
            authored("equals", json!("hello")),
        ],
        &[
            on_stdout("contains", json!("hello"), "hello\n", true),
            on_stdout("equals", json!("hello"), "hello\n", false),
        ],
        &["--fresh", "--json"],
    );
    assert_eq!(code, 1, "{out}\n{err}");
    assert_eq!(parse_json(&out)["summary"]["disagree"], 0, "{out}");
}

#[test]
fn review_6_a_prompt_only_step_does_not_block_agreement() {
    let (sb, project) = (sandbox(), tempdir().unwrap());
    let root = project.path();
    code_project(root, Some("python3 app.py"), |doc| {
        let step = |id: &str| {
            json!({"id": id, "op": "main", "input": {"argv": ["hello"], "stdin": "\n"},
            "checks": {"1": [["result", "/stdout", "=", "hello\n"]]}})
        };
        let mut prompt_only = step("two");
        prompt_only["target"] = json!("prompt");
        *doc = json!({"entry_path": "prompts/app.prompt.md", "steps": [step("one"), prompt_only]});
    });
    let graded = [on_stdout("equals", json!("hello\n"), "hello\n", true)];
    let origin = peer(json!([["one", graded], ["two", graded]]));
    let (code, out, err) = pdd(root, &sb, &origin, &[&BOTH[..], &["--fresh"]].concat());
    assert_eq!(code, 0, "{out}\n{err}");
}
