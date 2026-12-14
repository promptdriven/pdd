use super::*;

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
        "# Prompt: prompts/other.prompt.md\nVALUE = 1\n",
    );
    write_file(
        root,
        "pdd-bindings.json",
        r#"{"schema_version":"pdd.bindings.v1","modules":[{"module":"bound.py","prompt":"prompts/app.prompt.md"}]}"#,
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
    let record = parse_json(&passed);
    assert_eq!(record["schema_version"], 1);
    assert_eq!(record["prompt"], "prompts/app.prompt.md");
    assert_eq!(record["code_verification"]["verification_scope"], "code");
    assert_eq!(
        record["code_verification"]["prompt_sha256"],
        pdd_runtime::client::auth::sha256_hex(prompt.as_bytes())
    );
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
        "# Prompt: prompts/other.prompt.md\nVALUE = 2\n",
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
