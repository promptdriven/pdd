//! Native-only stale artifact-path lint (ENG-019 / #3906).
//!
//! Positive and negative controls for the `native-only-stale-path` rule: only
//! explicit, concrete, repository-relative artifact references in
//! `kind: native-only` prompts are reported, and existing paths, Markdown
//! links, prose, fenced examples, directories, globs, URLs, traversal,
//! placeholders and planned/illustrative references stay quiet.

use pdd_lint::rules::scope::{resolve_lint_scope, LintScopeRequest};
use pdd_lint::rules::{lint_repo_project, ProjectLintRequest, ProjectLintResult};
use serde_json::json;
use std::fs;
use std::path::Path;
use tempfile::{tempdir, TempDir};

const RULE: &str = "native-only-stale-path";
const NATIVE_FRONTMATTER: &str =
    "---\nkind: native-only\nreason: Real host filesystem and subprocess effects.\n---\n";

struct Fixture {
    root: TempDir,
    files: Vec<String>,
}

impl Fixture {
    fn new() -> Self {
        Self {
            root: tempdir().unwrap(),
            files: Vec::new(),
        }
    }

    fn write(&mut self, path: &str, body: impl AsRef<[u8]>) {
        let full_path = self.root.path().join(path);
        fs::create_dir_all(full_path.parent().unwrap()).unwrap();
        fs::write(full_path, body).unwrap();
        if !self.files.iter().any(|file| file == path) {
            self.files.push(path.to_string());
        }
    }

    fn prompt(&mut self, name: &str, body: impl AsRef<[u8]>) {
        self.write(&format!("prompts/modules/{name}.prompt.md"), body);
    }

    fn config(&mut self, lint: serde_json::Value) {
        self.write("pdd.json", json!({ "lint": lint }).to_string());
    }

    fn lint(&self, targets: &[&str]) -> ProjectLintResult {
        let targets: Vec<String> = targets.iter().map(|t| t.to_string()).collect();
        lint_repo_project(ProjectLintRequest {
            root: self.root.path(),
            files: Some(&self.files),
            prompt_paths: Some(&targets),
            test_paths: None,
            scope: None,
            config: None,
            workspace_policy: None,
            trust_base_ref: Some("HEAD"),
            enforce_base_trust: false,
            require_full_story_criteria: false,
        })
    }
}

fn rule_findings(result: &ProjectLintResult) -> Vec<(&str, usize, &str)> {
    result
        .findings()
        .iter()
        .filter(|finding| finding.code() == RULE)
        .map(|finding| (finding.path(), finding.line(), finding.severity()))
        .collect()
}

fn line_of(body: &str, needle: &str) -> usize {
    body.lines()
        .position(|line| line.contains(needle))
        .unwrap_or_else(|| panic!("{needle} not in body"))
        + 1
}

fn rule_hits<'a>(
    result: &'a ProjectLintResult,
    path: &str,
) -> Vec<&'a pdd_lint::rules::LintFinding> {
    result
        .findings()
        .iter()
        .filter(|finding| finding.code() == RULE && finding.path() == path)
        .collect()
}

#[test]
fn native_only_prompt_reports_deleted_and_renamed_artifacts_only() {
    let mut repo = Fixture::new();
    repo.write(
        "src/native-host.mjs",
        "// Prompt: prompts/modules/native.prompt.md\n",
    );
    repo.write("src/helper.mjs", "export {};\n");
    let body = format!(
        "{NATIVE_FRONTMATTER}# Native host\n\n\
Own `src/native-host.mjs`.\n\n\
## Boundary and runtime contract\n\n\
- Existing artifact: `src/native-host.mjs`.\n\
- Missing artifact: `src/gone.mjs`.\n\
- Moved artifact: `src/old-name.mjs`.\n\
- Historical: `src/removed-file.mjs` was deleted.\n\
- Renamed from `src/renamed-file.mjs`.\n\
- Planned file: `src/planned.mjs` will be created after approval.\n\
- Example path: for example `src/example.mjs`.\n\
- May add `src/maybe.mjs` later.\n\
- Like `src/like.mjs`.\n\
- Directories: `src/` and `src/sub`.\n\
- Glob: `src/*.mjs`.\n\
- URL: `https://example.test/src/remote.mjs`.\n\
- Traversal: `../outside.mjs` and `src/../../outside.mjs`.\n\
- Placeholder: `tests/<S>.json`.\n\
- Prose without backticks: src/plain.mjs.\n\
- Valid link: [helper](../../src/helper.mjs).\n\
- Module-relative: `./runtime-seam.mjs`.\n\n\
## Real-host verification cases\n\n\
- `test/native-host.test.mjs` covers the host.\n\n\
```text\n\
src/fenced.mjs\n\
```\n"
    );
    repo.prompt("native", &body);
    repo.write("test/other.test.mjs", "// sentinel\n");

    let result = repo.lint(&["prompts/modules/native.prompt.md"]);

    assert_eq!(
        rule_findings(&result),
        [
            (
                "prompts/modules/native.prompt.md",
                line_of(&body, "src/gone.mjs"),
                "warn"
            ),
            (
                "prompts/modules/native.prompt.md",
                line_of(&body, "src/old-name.mjs"),
                "warn"
            ),
            (
                "prompts/modules/native.prompt.md",
                line_of(&body, "test/native-host.test.mjs"),
                "warn"
            ),
        ]
    );
    assert!(result.ok(), "{:?}", result.errors());
}

#[test]
fn non_native_only_prompts_and_runtime_interface_native_prompts() {
    let mut repo = Fixture::new();
    repo.write("src/module.mjs", "export {};\n");
    repo.prompt("checkable", "# Checkable\n\nUses `src/missing.mjs`.\n");
    let interface_body = "# Interface native\n\n## Boundary and runtime contract\n\n- Own `src/interface-missing.mjs`.\n\n<details><summary>Runtime interface</summary>\n\n```json\n{\"kind\":\"native-only\",\"status\":\"draft\",\"reason\":\"Binds real sockets.\"}\n```\n</details>\n";
    repo.prompt("interface-native", interface_body);

    let result = repo.lint(&[
        "prompts/modules/checkable.prompt.md",
        "prompts/modules/interface-native.prompt.md",
    ]);

    assert_eq!(
        rule_findings(&result),
        [(
            "prompts/modules/interface-native.prompt.md",
            line_of(interface_body, "src/interface-missing.mjs"),
            "warn"
        )]
    );
}

#[test]
fn rule_honors_ignore_paths_disable_severity_and_deny() {
    let mut repo = Fixture::new();
    repo.write("src/native-host.mjs", "export {};\n");
    let body = format!(
        "{NATIVE_FRONTMATTER}# Native host\n\nOwn `src/native-host.mjs`.\n\n- Missing: `src/gone.mjs`.\n"
    );
    repo.prompt("native", &body);
    let target = "prompts/modules/native.prompt.md";

    assert_eq!(rule_findings(&repo.lint(&[target])).len(), 1);

    repo.config(json!({ "rules": { RULE: "off" } }));
    assert!(rule_findings(&repo.lint(&[target])).is_empty(), "off");

    repo.config(json!({ "disable": [RULE] }));
    assert!(rule_findings(&repo.lint(&[target])).is_empty(), "disable");

    repo.config(json!({ "ignore_paths": [target] }));
    assert!(
        rule_findings(&repo.lint(&[target])).is_empty(),
        "ignored prompt"
    );

    repo.config(json!({ "ignore_paths": ["src/gone.mjs"] }));
    assert!(
        rule_findings(&repo.lint(&[target])).is_empty(),
        "ignored artifact"
    );

    repo.config(json!({ "rules": { RULE: "error" } }));
    let promoted = repo.lint(&[target]);
    assert_eq!(
        rule_findings(&promoted),
        [(target, line_of(&body, "src/gone.mjs"), "error")]
    );
    assert!(!promoted.ok(), "an error finding fails lint");

    repo.config(json!({ "deny": [RULE] }));
    let denied = repo.lint(&[target]);
    assert_eq!(rule_findings(&denied)[0].2, "error");
    assert!(!denied.ok());
}

#[test]
fn wrong_letter_case_is_reported_with_the_actual_path() {
    let mut repo = Fixture::new();
    repo.write("src/Case.mjs", "export {};\n");
    repo.prompt(
        "native",
        format!("{NATIVE_FRONTMATTER}# Native host\n\n- Module: `src/case.mjs`.\n"),
    );

    let result = repo.lint(&["prompts/modules/native.prompt.md"]);

    let findings = result
        .findings()
        .iter()
        .filter(|finding| finding.code() == RULE)
        .collect::<Vec<_>>();
    assert_eq!(findings.len(), 1);
    assert!(
        findings[0].message().contains("src/Case.mjs"),
        "{}",
        findings[0].message()
    );
    assert!(findings[0].message().contains("letter case"));
}

#[test]
fn bulleted_own_line_is_an_artifact_claim() {
    let mut repo = Fixture::new();
    repo.write("test/sentinel.test.mjs", "// sentinel\n");
    let body = format!("{NATIVE_FRONTMATTER}# Native host\n\n- Own `elsewhere/missing.mjs`.\n");
    repo.prompt("native", &body);

    assert_eq!(
        rule_findings(&repo.lint(&["prompts/modules/native.prompt.md"])),
        [(
            "prompts/modules/native.prompt.md",
            line_of(&body, "elsewhere/missing.mjs"),
            "warn"
        )]
    );
}

#[test]
fn scoped_lint_uses_the_full_repository_index_for_leading_directories() {
    let mut repo = Fixture::new();
    let body = format!("{NATIVE_FRONTMATTER}# Native host\n\n- Helper: `other/missing.mjs`.\n");
    repo.prompt("native", &body);
    repo.write("other/present.mjs", "export {};\n");
    let full_files = repo.files.clone();
    let words = vec!["prompts/modules/native.prompt.md".to_string()];
    let mut scope = resolve_lint_scope(&LintScopeRequest {
        root: repo.root.path(),
        cwd: repo.root.path(),
        files: &full_files,
        words: &words,
        diff_base_sha: None,
        diff_entries: None,
        touched_files: None,
        extra_deleted_paths: None,
        workspace_policy: None,
    });
    // The caller narrows `files` to the report subset while the scope keeps the full index.
    let narrowed = vec!["prompts/modules/native.prompt.md".to_string()];
    let result = lint_repo_project(ProjectLintRequest {
        root: repo.root.path(),
        files: Some(&narrowed),
        prompt_paths: None,
        test_paths: None,
        scope: Some(&mut scope),
        config: None,
        workspace_policy: None,
        trust_base_ref: Some("HEAD"),
        enforce_base_trust: false,
        require_full_story_criteria: false,
    });

    assert_eq!(
        rule_findings(&result),
        [(
            "prompts/modules/native.prompt.md",
            line_of(&body, "other/missing.mjs"),
            "warn"
        )]
    );
}

#[test]
fn real_upstream_native_only_examples() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let prompts = [
        "prompts/cli/client-jit-host.prompt.md",
        "prompts/cli/live-local-host.prompt.md",
        "prompts/cli/pdd-agy.prompt.md",
        "prompts/cli/prompt-tests-words.prompt.md",
        "prompts/cli/runtime-exit.prompt.md",
        "prompts/cli/runtime-seam.prompt.md",
        "prompts/cli/scenario-compile.prompt.md",
        "prompts/cli/test-selection.prompt.md",
    ];
    if prompts.iter().any(|prompt| !root.join(prompt).is_file()) {
        return;
    }
    let targets: Vec<String> = prompts.iter().map(|prompt| prompt.to_string()).collect();
    let result = lint_repo_project(ProjectLintRequest {
        root: &root,
        files: None,
        prompt_paths: Some(&targets),
        test_paths: None,
        scope: None,
        config: None,
        workspace_policy: None,
        trust_base_ref: Some("HEAD"),
        enforce_base_trust: false,
        require_full_story_criteria: false,
    });

    // Durable invariant: each artifact the live-local-host prompt names is reported
    // exactly when it is absent from disk, so fixing the prompt upstream keeps this green.
    let live = rule_hits(&result, "prompts/cli/live-local-host.prompt.md");
    for path in [
        "src/core/live-local-host.mjs",
        "test/live-local-host.test.mjs",
        "test/live-local-consent.test.mjs",
        "test/helpers/live-local-consent-pty.py",
        "test/live-local-cancel.test.mjs",
        "test/helpers/live-local-cancel-pty.py",
    ] {
        let exists = root.join(path).exists();
        let reported = live
            .iter()
            .any(|finding| finding.message().contains(&format!("\"{path}\"")));
        assert_eq!(
            reported, !exists,
            "{path}: exists={exists}, reported={reported} ({live:?})"
        );
    }
    for clean in [
        "prompts/cli/client-jit-host.prompt.md",
        "prompts/cli/pdd-agy.prompt.md",
    ] {
        let hits = rule_hits(&result, clean);
        assert!(hits.is_empty(), "{clean} must stay clean: {hits:?}");
    }
}
