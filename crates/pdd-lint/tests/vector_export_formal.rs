use pdd_lint::vector_export::{
    export_formal_vectors, run_vector_export_with_io, VectorExportOptions, VectorExportRequest,
};
use serde_json::{json, Value};
use std::{env, fs, path::Path};

const SELECTED: &str = "prompts/selected.prompt.md";
const OTHER: &str = "prompts/other.prompt.md";

#[test]
fn entry_selection_precedes_limit_and_split() {
    let mut spec = json!({
        "entry_path": SELECTED,
        "cases": [
            {"entry_path": OTHER, "op": "lookup", "expect": {"/ok": true}},
            {"expect": {"/ok": true}},
            {"entry_path": SELECTED, "op": "lookup", "expect": {"/ok": true}}
        ]
    });
    let mut opts = VectorExportOptions {
        entry_path: Some(SELECTED),
        default_op: Some("read"),
        max_steps: 2,
        ..VectorExportOptions::default()
    };
    let result = export_formal_vectors(&spec, &opts).expect("selected cases fit the limit");
    assert_eq!(result.files().len(), 1);
    let doc = result.files()[0].doc();
    assert_eq!(doc["entry_path"], SELECTED);
    assert_eq!(doc["steps"][0]["id"], "case-2");
    assert_eq!(doc["steps"][0]["op"], "read");
    assert_eq!(doc["steps"][1]["id"], "case-3");
    assert_eq!(doc["steps"][1]["op"], "lookup");

    for (entry, limit, code) in [
        (None, 2, "max-steps-exceeded"),
        (Some(SELECTED), 1, "max-steps-exceeded"),
        (Some("prompts/missing.prompt.md"), 2, "missing-cases"),
    ] {
        opts.entry_path = entry;
        opts.max_steps = limit;
        assert_eq!(
            export_formal_vectors(&spec, &opts).unwrap_err().code(),
            code
        );
    }

    opts.entry_path = Some(SELECTED);
    opts.max_steps = 1;
    opts.split = true;
    let result = export_formal_vectors(&spec, &opts).unwrap();
    let ids: Vec<_> = result
        .files()
        .iter()
        .map(|file| file.doc()["steps"][0]["id"].as_str().unwrap())
        .collect();
    assert_eq!(ids, ["case-2", "case-3"]);

    opts.max_steps = 2;
    spec["cases"][2]["input"] = json!({"ok": {"$step": "case-2#/ok"}});
    assert!(export_formal_vectors(&spec, &opts).is_ok());
    for reference in ["case-1#/ok", "case-2 #/ok"] {
        spec["cases"][2]["input"] = json!({"ok": {"$step": reference}});
        assert_eq!(
            export_formal_vectors(&spec, &opts).unwrap_err().code(),
            "invalid-step-ref"
        );
    }
}

#[test]
fn entry_defaults_and_case_validation_apply_across_selection() {
    for (top_entry, case_entry, selector, expected) in [
        (Some(OTHER), None, Some(SELECTED), vec!["case-1", "case-2"]),
        (Some(OTHER), Some(SELECTED), Some(SELECTED), vec!["case-2"]),
        (
            None,
            Some(SELECTED),
            Some(SELECTED),
            vec!["case-1", "case-2"],
        ),
        (Some(OTHER), Some(SELECTED), None, vec!["case-1", "case-2"]),
    ] {
        let mut spec = json!({"default_op": "read", "cases": [
            {"expect": {"/ok": true}},
            {"expect": {"/ok": true}}
        ]});
        if let Some(entry) = top_entry {
            spec["entry_path"] = json!(entry);
        }
        if let Some(entry) = case_entry {
            spec["cases"][1]["entry_path"] = json!(entry);
        }
        let result = export_formal_vectors(
            &spec,
            &VectorExportOptions {
                entry_path: selector,
                ..VectorExportOptions::default()
            },
        )
        .unwrap();
        let doc = result.files()[0].doc();
        assert_eq!(doc["entry_path"], selector.or(top_entry).unwrap());
        let ids: Vec<_> = doc["steps"]
            .as_array()
            .unwrap()
            .iter()
            .map(|step| step["id"].as_str().unwrap())
            .collect();
        assert_eq!(ids, expected);
    }

    let mut spec = json!({"default_op": "read", "cases": [
        {"entry_path": OTHER, "expect": {"/ok": true}},
        {"entry_path": SELECTED, "expect": {"/ok": true}}
    ]});
    let opts = VectorExportOptions {
        entry_path: Some(SELECTED),
        ..VectorExportOptions::default()
    };
    assert!(export_formal_vectors(&spec, &VectorExportOptions::default()).is_ok());
    spec["cases"][0]["expect"] = json!({"bad pointer": true});
    assert_eq!(
        export_formal_vectors(&spec, &opts).unwrap_err().code(),
        "invalid-pointer"
    );
    spec["cases"][0]["expect"] = json!({"/ok": true});
    spec["cases"][0]["id"] = json!("case-2");
    assert_eq!(
        export_formal_vectors(&spec, &opts).unwrap_err().code(),
        "duplicate-step-id"
    );
}

fn run_export(root: &Path, out: &str, write: bool, split: bool) -> (i32, Vec<u8>, String) {
    let spec = json!({
        "entry_path": SELECTED,
        "default_op": "read",
        "cases": [{"expect": {"/ok": true}}, {"expect": {"/ok": true}}]
    });
    let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
    let code = run_vector_export_with_io(
        &VectorExportRequest {
            cwd: root,
            input_path: Some("-"),
            out_path: Some(out),
            story_path: None,
            entry_path: None,
            op: None,
            criterion: None,
            max_steps: if split { 1 } else { 2 },
            split,
            write,
            json: true,
        },
        Some(&spec.to_string()),
        &mut stdout,
        &mut stderr,
    );
    (code, stdout, String::from_utf8(stderr).unwrap())
}

fn output_arg(path: &Path) -> String {
    path.to_str().unwrap().replace('\\', "/")
}

#[test]
fn dry_run_previews_and_absolute_temp_output_writes() {
    let repo = tempfile::tempdir().unwrap();
    let output = tempfile::tempdir().unwrap();
    let preview = output.path().join("preview.json");
    let (code, stdout, stderr) = run_export(repo.path(), &output_arg(&preview), false, false);
    assert_eq!(code, 0, "{stderr}");
    let report: Value = serde_json::from_slice(&stdout).unwrap();
    assert_eq!(report["files"][0]["path"], output_arg(&preview));
    assert_eq!(report["written"], false);
    assert!(!preview.exists());

    let target = output.path().join("out.json");
    let (code, stdout, stderr) = run_export(repo.path(), &output_arg(&target), true, false);
    assert_eq!(code, 0, "{stderr}");
    let report: Value = serde_json::from_slice(&stdout).unwrap();
    let written: Value = serde_json::from_slice(&fs::read(&target).unwrap()).unwrap();
    assert_eq!(report["written"], true);
    assert_eq!(written, report["files"][0]["doc"]);

    let base = output.path().join("split.json");
    let (code, _, stderr) = run_export(repo.path(), &output_arg(&base), true, true);
    assert_eq!(code, 0, "{stderr}");
    assert!(output.path().join("split-01.json").is_file());
    assert!(output.path().join("split-02.json").is_file());
    assert!(!base.exists());
}

#[test]
fn write_refuses_unsafe_paths() {
    let parent = tempfile::tempdir().unwrap();
    let repo = parent.path().join("repo");
    fs::create_dir(&repo).unwrap();
    fs::write(repo.join("file"), "unchanged").unwrap();
    fs::create_dir(repo.join("directory.json")).unwrap();
    let temp_root = fs::canonicalize(env::temp_dir()).unwrap();
    let outside = temp_root
        .parent()
        .unwrap()
        .join("vector-export-outside.json");

    for out in [
        "../escape.json",
        "directory/../escape.json",
        "bad\0name.json",
        "bad\\name.json",
        "./out.json",
        "out.json/",
        "directory//out.json",
        "directory/./out.json",
        ".git/out.json",
        "file/out.json",
        "directory.json",
        &output_arg(&outside),
    ] {
        let (code, _, stderr) = run_export(&repo, out, true, false);
        assert_eq!(code, 2, "{out:?}: {stderr}");
    }
    assert!(!parent.path().join("escape.json").exists());
    assert!(!repo.join("escape.json").exists());
    assert_eq!(fs::read_to_string(repo.join("file")).unwrap(), "unchanged");
}

#[cfg(unix)]
#[test]
fn symlink_refusals_preflight_base_and_all_split_targets() {
    use std::os::unix::fs::symlink;

    let repo = tempfile::tempdir().unwrap();
    let output = tempfile::tempdir().unwrap();
    let protected = output.path().join("protected.json");
    fs::write(&protected, "unchanged").unwrap();
    symlink(output.path(), repo.path().join("link")).unwrap();
    symlink(output.path(), output.path().join("link")).unwrap();
    symlink(&protected, output.path().join("base.json")).unwrap();
    symlink(&protected, output.path().join("split-02.json")).unwrap();

    for (out, split) in [
        ("link/created.json".to_string(), false),
        (output_arg(&output.path().join("link/created.json")), false),
        (output_arg(&output.path().join("base.json")), false),
        (output_arg(&output.path().join("base.json")), true),
        (output_arg(&output.path().join("split.json")), true),
    ] {
        let (code, _, stderr) = run_export(repo.path(), &out, true, split);
        assert_eq!(code, 2, "{out}: {stderr}");
        assert!(stderr.contains("symlink"), "{out}: {stderr}");
    }
    let label = output_arg(&output.path().join("link/created.json"));
    let (code, _, stderr) = run_export(repo.path(), &label, false, false);
    assert_eq!(code, 0, "{stderr}");
    assert_eq!(fs::read_to_string(&protected).unwrap(), "unchanged");
    for name in ["base-01.json", "split-01.json", "created.json"] {
        assert!(!output.path().join(name).exists(), "{name}");
    }
}
