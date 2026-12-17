use pdd_lint::runner::{run_local_lint_buffered, LocalLintRequest};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;
use std::process::Command;

fn write(root: &Path, rel: &str, text: &str) {
    let full = root.join(rel);
    fs::create_dir_all(full.parent().unwrap()).unwrap();
    fs::write(full, text).unwrap();
}

fn init_git(root: &Path) {
    for args in [
        &["init", "-q", "-b", "main"][..],
        &["add", "-A"][..],
        &["commit", "-q", "-m", "init"][..],
    ] {
        let out = Command::new("git")
            .args(args)
            .current_dir(root)
            .env("GIT_AUTHOR_NAME", "Test")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "Test")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .output()
            .unwrap();
        assert!(out.status.success(), "{args:?}: {out:?}");
    }
}

#[test]
fn unified_offline_runner_reports_unchecked_criteria_and_ignores_legacy_prompt_health_config() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    write(
        root,
        "pdd.json",
        &json!({
            "lint": {
                "prompt_health": { "max_bytes": 100 }
            }
        })
        .to_string(),
    );
    write(
        root,
        "prompts/calc.prompt.md",
        "# Calc\n\nAdds two numbers.\n\n## Dependencies\n\nNone.\n",
    );
    write(
        root,
        "user_stories/calc.md",
        "# Calc\n\n## Acceptance criteria\n\n1. Adding 1 and 2 returns 3.\n2. Adding 2 and 2 returns 4.\n",
    );
    write(
        root,
        "tests/calc.json",
        r#"{"entry_path":"prompts/calc.prompt.md","steps":[{"id":"s1","op":"add","input":{"a":1,"b":2},"checks":{"1":[["result","/sum","=",3]]}}]}"#,
    );
    init_git(root);

    let mut out = String::new();
    let mut err = String::new();
    let mut req = LocalLintRequest::new(root, &[]);
    req.json = true;
    let rc = run_local_lint_buffered(&req, &mut out, &mut err);
    assert_eq!(rc, 1, "out={out} err={err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    let codes: Vec<&str> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["code"].as_str())
        .collect();
    assert!(
        codes.contains(&"unchecked-criteria"),
        "buffered Tier-0 runner must emit canonical unchecked-criteria: {codes:?}"
    );
    assert!(
        !codes.contains(&"story-unbound-criteria"),
        "deleted story-unbound-criteria must not fire: {codes:?}"
    );
    assert!(
        !codes.contains(&"pdd-config-invalid"),
        "legacy lint.prompt_health must be ignored gracefully: {codes:?}"
    );
    assert!(
        doc["notes"]
            .as_array()
            .unwrap()
            .iter()
            .any(|n| n.as_str().is_some_and(|s| s.contains("lint.prompt_health"))),
        "expected deprecation note for lint.prompt_health: {doc}"
    );
}

#[test]
fn plan_missing_prompt_warns_without_unlisted_nag_or_prose_boundary_scraping() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    write(
        root,
        "product/map.md",
        "# App: map\n\n## Parts\n| Part | Folder | What it is |\n|---|---|---|\n| api | prompts/api | API |\n| web | prompts/web | Web |\n",
    );
    write(
        root,
        "product/plan.md",
        "# App: plan\n\n## Boundaries\n| Alpha | Beta | Gamma |\n|---|---|---|\n| a | b | c |\n\n## Prompts\n\n- `prompts/api/present.prompt.md`\n- `prompts/api/missing.prompt.md`\n",
    );
    write(
        root,
        "prompts/api/present.prompt.md",
        "# Present\n\n## Dependencies\n\nNone.\n",
    );
    write(
        root,
        "prompts/web/extra.prompt.md",
        "# Extra\n\nUnlisted prompt on disk.\n\n## Dependencies\n\nNone.\n",
    );
    init_git(root);

    let mut out = String::new();
    let mut err = String::new();
    let mut req = LocalLintRequest::new(root, &[]);
    req.json = true;
    let rc = run_local_lint_buffered(&req, &mut out, &mut err);
    assert_eq!(rc, 0, "out={out} err={err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    let findings = doc["findings"].as_array().unwrap();
    let codes: Vec<&str> = findings.iter().filter_map(|f| f["code"].as_str()).collect();
    assert_eq!(
        codes,
        vec!["product-prompt-inventory-drift"],
        "expected only missing-prompt drift, got: {findings:?}"
    );
    assert!(findings[0]["message"]
        .as_str()
        .unwrap()
        .contains("prompts/api/missing.prompt.md"));
    assert!(!findings[0]["message"]
        .as_str()
        .unwrap()
        .contains("prompts/web/extra.prompt.md"));
}

mod native_artifact_paths {
    //! Native-only stale artifact-path lint (#3906).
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
    fn generated_site_relative_urls_in_table_do_not_trigger_false_warnings() {
        let mut repo = Fixture::new();
        repo.write("docs/source.md", "# Source\n");
        repo.write("site/config.json", "{}\n");
        let body = format!(
            "{NATIVE_FRONTMATTER}# Docs site publisher\n\n\
## Published pages\n\n\
| Source | Generated file | Browser URL |\n\
|---|---|---|\n\
| `docs/source.md` | `site/dist/docs/page.html` | `./docs/page.html` |\n\
| `docs/source.md` | `site/public/docs/guide.html` | `./docs/guide.html` |\n"
        );
        repo.prompt("site-publisher", &body);

        // Before build output exists on disk (clean CI checkout)
        let clean_result = repo.lint(&["prompts/modules/site-publisher.prompt.md"]);
        assert!(
            rule_findings(&clean_result).is_empty(),
            "{:#?}",
            clean_result.findings()
        );

        // After build output exists on disk outside Git (untracked site/dist/docs/page.html)
        let built_html = repo.root.path().join("site/dist/docs/page.html");
        fs::create_dir_all(built_html.parent().unwrap()).unwrap();
        fs::write(&built_html, "<html></html>\n").unwrap();

        let built_result = repo.lint(&["prompts/modules/site-publisher.prompt.md"]);
        assert!(
            rule_findings(&built_result).is_empty(),
            "{:#?}",
            built_result.findings()
        );
    }

    #[test]
    fn generated_site_table_still_flags_missing_and_wrong_case_authored_sources() {
        let mut repo = Fixture::new();
        repo.write("docs/source.md", "# Source\n");
        // HTML only exists in untracked build output, not in docs/.
        let built_html = repo.root.path().join("site/dist/docs/page.html");
        fs::create_dir_all(built_html.parent().unwrap()).unwrap();
        fs::write(&built_html, "<html></html>\n").unwrap();

        let body = format!(
            "{NATIVE_FRONTMATTER}# Docs site publisher\n\n\
| Source | Generated file | Browser URL |\n\
|---|---|---|\n\
| `docs/source.md` | `site/dist/docs/page.html` | `./docs/page.html` |\n\
| `docs/missing.md` | `site/dist/docs/missing.html` | `./docs/missing.html` |\n\
| `./docs/absent.md` | `site/dist/docs/absent.html` | `./docs/absent.html` |\n\
| `docs/Source.md` | `site/dist/docs/case.html` | `./docs/case.html` |\n\
| `./docs/Source.md` | `site/dist/docs/rel-case.html` | `./docs/rel-case.html` |\n"
        );
        repo.prompt("site-publisher", &body);

        let result = repo.lint(&["prompts/modules/site-publisher.prompt.md"]);
        let findings: Vec<_> = result
            .findings()
            .iter()
            .filter(|finding| finding.code() == RULE)
            .collect();

        assert_eq!(
            rule_findings(&result),
            [
                (
                    "prompts/modules/site-publisher.prompt.md",
                    line_of(&body, "`docs/missing.md`"),
                    "warn"
                ),
                (
                    "prompts/modules/site-publisher.prompt.md",
                    line_of(&body, "`./docs/absent.md`"),
                    "warn"
                ),
                (
                    "prompts/modules/site-publisher.prompt.md",
                    line_of(&body, "`docs/Source.md`"),
                    "warn"
                ),
                (
                    "prompts/modules/site-publisher.prompt.md",
                    line_of(&body, "`./docs/Source.md`"),
                    "warn"
                ),
            ]
        );
        assert!(findings[0].message().contains("docs/missing.md"));
        assert!(findings[1].message().contains("docs/absent.md"));
        assert!(findings[2].message().contains("docs/source.md"));
        assert!(findings[2].message().contains("letter case"));
        assert!(findings[3].message().contains("docs/source.md"));
        assert!(findings[3].message().contains("letter case"));
    }

    #[test]
    fn inline_labeled_relative_urls_stay_quiet_while_unlabeled_docs_html_still_warns() {
        let mut repo = Fixture::new();
        repo.write("docs/source.md", "# Source\n");
        let built_html = repo.root.path().join("site/dist/docs/page.html");
        fs::create_dir_all(built_html.parent().unwrap()).unwrap();
        fs::write(&built_html, "<html></html>\n").unwrap();

        let body = format!(
            "{NATIVE_FRONTMATTER}# Docs site publisher\n\n\
- Browser URL: `./docs/page.html`.\n\
- Renders `docs/source.md` to browser URL `./docs/page.html`.\n\
- Renders `docs/missing.md` to browser URL `./docs/page.html`.\n\
- Browser URLs: `./docs/page.html` and `./docs/other.html`, built from `docs/absent.md`.\n\
- Links to `./docs/page.html` from the sidebar.\n\
- `./docs/page.html` (browser URL) is rendered from `docs/source.md`.\n\
- Root-relative URL `/docs/page.html` resolves from the site root.\n\
- Authored HTML file: `docs/page.html`.\n\
- Relative authored HTML file: `./docs/page.html`.\n\
- The URL builder lives in `docs/builder.md`.\n\
- Serve the browser URL. `docs/after-period.md` creates it.\n\
- The README links to `docs/guide.md`.\n\
- Docs link `docs/manual.md`.\n\
- Browser URL `./docs/page.html`, `docs/sibling.md`.\n\n\
| Source | Link |\n\
|---|---|\n\
| `docs/source.md` | `./docs/page.html` |\n\
| `docs/source.md` | `docs/missing-link.md` |\n\n\
| Source | Browser URL |\n\
|---|---|---|\n\
| `docs/source.md` | `./docs/mismatched-table.html` |\n"
        );
        repo.prompt("site-publisher", &body);

        let result = repo.lint(&["prompts/modules/site-publisher.prompt.md"]);
        assert_eq!(
            rule_findings(&result),
            [
                (
                    "prompts/modules/site-publisher.prompt.md",
                    line_of(&body, "`docs/missing.md`"),
                    "warn"
                ),
                (
                    "prompts/modules/site-publisher.prompt.md",
                    line_of(&body, "`docs/absent.md`"),
                    "warn"
                ),
                (
                    "prompts/modules/site-publisher.prompt.md",
                    line_of(&body, "Authored HTML file: `docs/page.html`"),
                    "warn"
                ),
                (
                    "prompts/modules/site-publisher.prompt.md",
                    line_of(&body, "Relative authored HTML file: `./docs/page.html`"),
                    "warn"
                ),
                (
                    "prompts/modules/site-publisher.prompt.md",
                    line_of(&body, "`docs/builder.md`"),
                    "warn"
                ),
                (
                    "prompts/modules/site-publisher.prompt.md",
                    line_of(&body, "`docs/after-period.md`"),
                    "warn"
                ),
                (
                    "prompts/modules/site-publisher.prompt.md",
                    line_of(&body, "`docs/guide.md`"),
                    "warn"
                ),
                (
                    "prompts/modules/site-publisher.prompt.md",
                    line_of(&body, "`docs/manual.md`"),
                    "warn"
                ),
                (
                    "prompts/modules/site-publisher.prompt.md",
                    line_of(&body, "`docs/sibling.md`"),
                    "warn"
                ),
                (
                    "prompts/modules/site-publisher.prompt.md",
                    line_of(&body, "`docs/missing-link.md`"),
                    "warn"
                ),
                (
                    "prompts/modules/site-publisher.prompt.md",
                    line_of(&body, "`./docs/mismatched-table.html`"),
                    "warn"
                ),
            ]
        );
    }

    #[test]
    fn repository_native_only_prompts_have_no_stale_artifact_paths() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let result = lint_repo_project(ProjectLintRequest {
            root: &root,
            files: None,
            prompt_paths: None,
            test_paths: None,
            scope: None,
            config: None,
            workspace_policy: None,
            trust_base_ref: Some("HEAD"),
            enforce_base_trust: false,
        });

        let stale_paths: Vec<_> = result
            .findings()
            .iter()
            .filter(|finding| finding.code() == RULE)
            .collect();
        assert!(stale_paths.is_empty(), "{stale_paths:#?}");
    }
}
