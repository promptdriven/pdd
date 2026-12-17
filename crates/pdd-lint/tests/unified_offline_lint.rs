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
    //! Native-only stale artifact-path lint (#3906, #4208).
    //!
    //! Positive and negative controls for `native-only-stale-path`: checks ONLY
    //! explicit repository-artifact declarations in `kind: native-only` prompts
    //! (`owns:` frontmatter, `Own \`path\`` lines, and non-dependency relative
    //! Markdown links to repo files). Loose backticked strings in prose or
    //! tables (generated outputs, browser URLs, API paths, etc.) are never
    //! scraped or flagged.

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

        fn write_untracked(&self, path: &str, body: impl AsRef<[u8]>) {
            let full_path = self.root.path().join(path);
            fs::create_dir_all(full_path.parent().unwrap()).unwrap();
            fs::write(full_path, body).unwrap();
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
    fn issue_4208_generated_site_table_has_zero_warnings_and_explicit_refs_are_strict() {
        let mut repo = Fixture::new();
        repo.write("docs/source.md", "# Source\n");
        // Untracked build artifact exists on disk only, never in Git-visible files.
        repo.write_untracked("site/dist/docs/page.html", "<html>page</html>\n");

        let clean_body = "\
---
kind: native-only
reason: Builds and serves the static documentation site.
owns:
  - docs/source.md
---
# Docs publisher

Own `docs/source.md`.

Links to [source](../../docs/source.md), [external](https://docs.example.test/docs/page.html),
[site root](/docs/page.html), and [section](#routes).

## Routes

| Source | Generated file | Browser URL |
| --- | --- | --- |
| `docs/source.md` | `site/dist/docs/page.html` | `./docs/page.html` |

Random prose mentioning `src/nonexistent.mjs`, `api/v1/items.json`, and `s3/bucket/out.html` stays quiet.
";
        repo.prompt("site-clean", clean_body);
        let clean = repo.lint(&["prompts/modules/site-clean.prompt.md"]);
        assert!(
            rule_findings(&clean).is_empty(),
            "expected 0 native-only-stale-path findings: {:?}",
            clean.findings()
        );
        assert!(clean.ok(), "{:?}", clean.errors());

        // Missing or wrong-case explicit declarations (`owns:`, `Own`, Markdown link) must warn with exact case.
        let bad_body = "\
---
kind: native-only
reason: Builds and serves the static documentation site.
owns:
  - docs/Source.md
  - docs/missing-owned.md
---
# Docs publisher

Own `docs/Source.md` and `docs/missing-own.md`.

See [wrong case](../../docs/Source.md) and [missing](../../docs/missing-link.md).
";
        repo.prompt("site-bad", bad_body);
        let bad = repo.lint(&["prompts/modules/site-bad.prompt.md"]);
        let stale: Vec<_> = bad.findings().iter().filter(|f| f.code() == RULE).collect();
        assert_eq!(stale.len(), 6, "{stale:#?}");

        let case_findings: Vec<_> = stale
            .iter()
            .filter(|f| {
                f.message().contains("docs/source.md") && f.message().contains("letter case")
            })
            .collect();
        assert_eq!(
            case_findings.len(),
            3,
            "expected 3 wrong-case findings (owns:, Own, link): {stale:#?}"
        );
        assert_eq!(
            case_findings[0].line(),
            line_of(bad_body, "- docs/Source.md")
        );
        assert_eq!(
            case_findings[1].line(),
            line_of(bad_body, "Own `docs/Source.md`")
        );
        assert_eq!(
            case_findings[2].line(),
            line_of(bad_body, "../../docs/Source.md")
        );

        assert!(stale
            .iter()
            .any(|f| f.message().contains("docs/missing-owned.md")));
        assert!(stale
            .iter()
            .any(|f| f.message().contains("docs/missing-own.md")));
        assert!(stale
            .iter()
            .any(|f| f.message().contains("docs/missing-link.md")));
        assert!(bad.ok(), "{:?}", bad.errors());
    }

    #[test]
    fn native_only_prompt_checks_only_owns_own_lines_and_markdown_links() {
        let mut repo = Fixture::new();
        repo.write(
            "src/native-host.mjs",
            "// Prompt: prompts/modules/native.prompt.md\n",
        );
        repo.write("src/helper.mjs", "export {};\n");
        let body = format!(
            "{NATIVE_FRONTMATTER}# Native host\n\n\
Own `src/native-host.mjs` and `src/gone.mjs`.\n\n\
## Runtime notes\n\n\
- Plain backticked prose is never scraped: `src/old-name.mjs`, `test/native-host.test.mjs`, `./docs/page.html`.\n\
- Valid link: [helper](../../src/helper.mjs).\n\
- Broken link: [missing](../../src/broken-link.mjs).\n\
- External URL link: [docs](https://example.test/src/remote.mjs).\n\
- Root-relative URL link: [page](/docs/page.html).\n\
- Fragment link: [top](#native-host).\n\n\
```markdown\n\
Own `src/fenced-own.mjs`.\n\
[fenced](../../src/fenced-link.mjs)\n\
```\n"
        );
        repo.prompt("native", &body);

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
                    line_of(&body, "src/broken-link.mjs"),
                    "warn"
                ),
            ]
        );
        assert!(result.ok(), "{:?}", result.errors());
    }

    #[test]
    fn markdown_links_honor_allowed_external_link_prefixes() {
        let mut repo = Fixture::new();
        let body = format!(
            "{NATIVE_FRONTMATTER}# Cross-root adapter\n\n\
See [shared doc](../../external-root/docs/spec.md) and [missing local](../../src/missing.rs).\n"
        );
        repo.prompt("cross-root", &body);
        repo.config(json!({
            "allowed_external_link_prefixes": ["../../external-root/"]
        }));

        let result = repo.lint(&["prompts/modules/cross-root.prompt.md"]);
        assert_eq!(
            rule_findings(&result),
            [(
                "prompts/modules/cross-root.prompt.md",
                line_of(&body, "src/missing.rs"),
                "warn"
            )]
        );
        assert!(result.ok(), "{:?}", result.errors());
    }

    #[test]
    fn non_native_only_prompts_and_runtime_interface_native_prompts() {
        let mut repo = Fixture::new();
        repo.write("src/module.mjs", "export {};\n");
        repo.prompt("checkable", "# Checkable\n\nOwn `src/missing.mjs`.\n");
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
        let body = "\
---
kind: native-only
reason: Real host filesystem and subprocess effects.
owns:
  - src/native-host.mjs
  - src/gone.mjs
---
# Native host
";
        repo.prompt("native", body);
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
            [(target, line_of(body, "src/gone.mjs"), "error")]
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
            format!("{NATIVE_FRONTMATTER}# Native host\n\nOwn `src/case.mjs`.\n"),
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
    fn scoped_lint_uses_the_full_repository_index_for_declared_artifacts() {
        let mut repo = Fixture::new();
        let body = "\
---
kind: native-only
reason: Real host filesystem and subprocess effects.
owns:
  - other/present.mjs
  - other/missing.mjs
---
# Native host
";
        repo.prompt("native", body);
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
                line_of(body, "other/missing.mjs"),
                "warn"
            )]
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
