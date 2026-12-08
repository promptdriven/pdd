use pdd_lint::rules::{lint_repo_project, ProjectLintRequest, ProjectLintResult};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};
use tempfile::{tempdir, TempDir};

const OVERSIZED: &str = "prompt-oversized";
const DENSE: &str = "prompt-dense-prose";
const MINIFIED: &str = "prompt-minified-json";
const DUPLICATED: &str = "prompt-duplicated-block";
const HEALTH_RULES: [&str; 4] = [OVERSIZED, DENSE, MINIFIED, DUPLICATED];
const RULE_BLOCK: &str =
    "- Validate the order identifier.\n- Check the order status.\n- Return the order summary.\n";
const ORDER_SCHEMA: &str = r#"{"additionalProperties":false,"properties":{"id":{"type":"string"},"status":{"type":"string"}}}"#;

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

    fn config(&mut self, lint: Value) {
        self.write("pdd.json", json!({ "lint": lint }).to_string());
    }

    fn lint(&self, targets: Option<&[String]>, enforce_base_trust: bool) -> ProjectLintResult {
        lint_repo_project(ProjectLintRequest {
            root: self.root.path(),
            files: Some(&self.files),
            prompt_paths: targets,
            test_paths: None,
            scope: None,
            config: None,
            workspace_policy: None,
            trust_base_ref: Some("HEAD"),
            enforce_base_trust,
            require_full_story_criteria: false,
        })
    }
}

fn health_findings(result: &ProjectLintResult) -> Vec<(&str, usize, &str, &str)> {
    result
        .findings()
        .iter()
        .filter(|finding| HEALTH_RULES.contains(&finding.code()))
        .map(|finding| {
            (
                finding.path(),
                finding.line(),
                finding.code(),
                finding.severity(),
            )
        })
        .collect()
}

fn json_line_with_chars(chars: usize) -> String {
    format!(
        "# Order\n\n```json\n{{\"label\":\"{}\"}}\n```\n",
        "é".repeat(chars - 12)
    )
}

fn git(root: &Path, args: &[&str]) {
    let output = Command::new("git")
        .args(["-c", "user.name=Test", "-c", "user.email=test@example.com"])
        .args(args)
        .current_dir(root)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn offline_project_reports_all_health_rules_deterministically_under_one_second() {
    let mut repo = Fixture::new();
    repo.prompt(
        "bytes",
        format!("# Large\n~~~text\n{}\n~~~\n", "x".repeat(65_536)),
    );
    repo.prompt(
        "lines",
        format!("# Long\n{}", "- Short rule.\n".repeat(500)),
    );
    repo.prompt(
        "dense",
        format!("# Dense\n\n- {}\n  {}\n", "é".repeat(750), "é".repeat(750)),
    );
    repo.prompt("json", json_line_with_chars(501));
    for name in ["order-a", "order-b", "order-c"] {
        let block = if name == "order-b" {
            RULE_BLOCK.replace("order ", "order   ")
        } else {
            RULE_BLOCK.to_string()
        };
        repo.prompt(name, format!("# {name}\n\n{block}"));
    }
    for index in 0..50 {
        repo.prompt(
            &format!("widget-{index}"),
            format!("# Widget {index}\n\nReturn the summary of widget {index}.\n"),
        );
    }

    let start = Instant::now();
    let result = repo.lint(None, false);
    let elapsed = start.elapsed();
    assert!(
        elapsed < Duration::from_secs(1),
        "offline lint took {elapsed:?}"
    );
    assert!(result.ok(), "{:?}", result.errors());
    let expected = [
        ("prompts/modules/bytes.prompt.md", 1, OVERSIZED, "warn"),
        ("prompts/modules/dense.prompt.md", 3, DENSE, "warn"),
        ("prompts/modules/json.prompt.md", 4, MINIFIED, "warn"),
        ("prompts/modules/lines.prompt.md", 1, OVERSIZED, "warn"),
        ("prompts/modules/order-a.prompt.md", 3, DUPLICATED, "warn"),
        ("prompts/modules/order-b.prompt.md", 3, DUPLICATED, "warn"),
        ("prompts/modules/order-c.prompt.md", 3, DUPLICATED, "warn"),
    ];
    assert_eq!(health_findings(&result), expected);
    assert_eq!(health_findings(&repo.lint(None, false)), expected);
    assert!(result
        .warnings()
        .iter()
        .any(|warning| warning.contains("64 KiB")));

    let target = ["prompts/modules/order-b.prompt.md".to_string()];
    assert_eq!(
        health_findings(&repo.lint(Some(&target), false)),
        [expected[5]]
    );
}

#[test]
fn crisp_prompts_skip_tables_fences_and_intentional_contract_references() {
    let mut repo = Fixture::new();
    let fields = "x".repeat(2_000);
    repo.prompt(
        "order-a",
        format!("# Order A\n\nReturn the order.\n\nField | Meaning\n--- | ---\nlabel | {fields}\n\n```text\n{fields}\n```\n\n~~~JSON\n{{\n  \"id\": \"A\",\n  \"status\": \"ready\"\n}}\n~~~\n\n{RULE_BLOCK}"),
    );
    repo.prompt(
        "order-b",
        format!("# Order B\n\n| Field |\n| --- |\n| {fields} |\n\n{RULE_BLOCK}\n{RULE_BLOCK}"),
    );
    repo.write(
        "prompts/other/order-c.prompt.md",
        format!("# Order C\n\n{RULE_BLOCK}"),
    );
    repo.write(
        "contracts/orders.md",
        "### order_record\n\nAn order summary.\n",
    );
    for name in ["widget-a", "widget-b", "widget-c"] {
        repo.prompt(
            name,
            format!(
                "# {name}\n\nReturn the widget.\n\n```json\n{{\"$contract\":\"../../contracts/orders.md#order_record\"}}\n```\n\n## Dependencies\n\n- Use the shared order record.\n- Validate the status first.\n- Return the shared order summary.\n"
            ),
        );
    }
    let result = repo.lint(None, false);
    assert!(result.ok(), "{:?}", result.errors());
    assert!(
        health_findings(&result).is_empty(),
        "{:?}",
        result.warnings()
    );
}

#[test]
fn closed_schema_field_lists_match_across_json_formatting_and_order() {
    let mut repo = Fixture::new();
    repo.prompt(
        "summary",
        format!("# Summary\n\n```json\n{ORDER_SCHEMA}\n```\n"),
    );
    repo.prompt(
        "receipt",
        format!("# Receipt\n\n```json\n{ORDER_SCHEMA}\n```\n"),
    );
    repo.prompt(
        "history",
        "# History\n\n~~~json\n{\n  \"properties\": { \"status\": {}, \"id\": {} },\n  \"additionalProperties\": false\n}\n~~~\n",
    );
    repo.prompt(
        "listing",
        format!(
            "# Listing\n\n```json\n{}\n```\n",
            ORDER_SCHEMA.replace("false", "true")
        ),
    );
    repo.prompt(
        "linked",
        format!(
            "# Linked\n\n```json\n{}\n```\n",
            ORDER_SCHEMA.replace("{\"type\":\"string\"}", "{\"$contract\":\"order.md#id\"}")
        ),
    );
    assert_eq!(
        health_findings(&repo.lint(None, false)),
        [
            ("prompts/modules/history.prompt.md", 3, DUPLICATED, "warn"),
            ("prompts/modules/receipt.prompt.md", 3, DUPLICATED, "warn"),
            ("prompts/modules/summary.prompt.md", 3, DUPLICATED, "warn"),
        ]
    );
}

#[test]
fn size_and_density_thresholds_have_strict_boundaries() {
    let mut repo = Fixture::new();
    for delta in [-1isize, 0, 1] {
        let suffix = (delta + 1).to_string();
        let prefix = "# Size\n~~~text\n";
        let closing = "\n~~~\n";
        let padding_bytes = (32_768 + delta) as usize - prefix.len() - closing.len();
        let padding = "é".repeat(padding_bytes / 2) + &"x".repeat(padding_bytes % 2);
        repo.prompt(
            &format!("bytes-{suffix}"),
            format!("{prefix}{padding}{closing}"),
        );
        repo.prompt(
            &format!("lines-{suffix}"),
            format!(
                "# Size\r\n{}",
                format!("- Rule {suffix}.\r\n").repeat((499 + delta) as usize)
            ),
        );
        repo.prompt(
            &format!("block-{suffix}"),
            format!("# Density\n\n{}\n", "é".repeat((1_500 + delta) as usize)),
        );
        repo.prompt(
            &format!("json-{suffix}"),
            json_line_with_chars((500 + delta) as usize),
        );
    }
    for prompt_bytes in [16_384, 16_385] {
        for line_bytes in [219, 220, 221] {
            let prefix = format!(
                "# Mean\n\n{}\n\n~~~text\n",
                "é".repeat(line_bytes / 2) + &"x".repeat(line_bytes % 2)
            );
            let padding = "x".repeat(prompt_bytes - prefix.len() - "\n~~~\n".len());
            repo.prompt(
                &format!("mean-{prompt_bytes}-{line_bytes}"),
                format!("{prefix}{padding}\n~~~\n"),
            );
        }
    }
    assert_eq!(
        health_findings(&repo.lint(None, false)),
        [
            ("prompts/modules/block-2.prompt.md", 3, DENSE, "warn"),
            ("prompts/modules/bytes-2.prompt.md", 1, OVERSIZED, "warn"),
            ("prompts/modules/json-2.prompt.md", 4, MINIFIED, "warn"),
            ("prompts/modules/lines-2.prompt.md", 1, OVERSIZED, "warn"),
            ("prompts/modules/mean-16385-221.prompt.md", 3, DENSE, "warn"),
        ]
    );
}

#[test]
fn project_json_controls_disable_severity_thresholds_and_base_trust() {
    let mut repo = Fixture::new();
    for name in ["order-a", "order-b"] {
        repo.prompt(
            name,
            format!("# {name}\n\n{RULE_BLOCK}\n```json\n{{\"id\":1}}\n```\n"),
        );
    }
    assert!(health_findings(&repo.lint(None, false)).is_empty());

    repo.config(json!({
        "disable": [OVERSIZED],
        "rules": { (DENSE): "off", (MINIFIED): "error" },
        "prompt_health": {
            "max_bytes": 16, "max_lines": 2, "dense_min_bytes": 16,
            "max_mean_prose_bytes": 4, "max_prose_chars": 4,
            "max_json_line_chars": 6, "min_duplicate_files": 2
        }
    }));
    git(repo.root.path(), &["init", "-q"]);
    git(repo.root.path(), &["add", "-A"]);
    git(repo.root.path(), &["commit", "-qm", "Fixture lint policy"]);

    let result = repo.lint(None, false);
    let expected = [
        ("prompts/modules/order-a.prompt.md", 3, DUPLICATED, "warn"),
        ("prompts/modules/order-a.prompt.md", 8, MINIFIED, "error"),
        ("prompts/modules/order-b.prompt.md", 3, DUPLICATED, "warn"),
        ("prompts/modules/order-b.prompt.md", 8, MINIFIED, "error"),
    ];
    assert_eq!(health_findings(&result), expected);
    assert!(!result.ok());

    repo.config(json!({ "prompt_health": { "max_bytes": 16, "max_prose_chars": 4 } }));
    let tightened = repo.lint(None, false);
    assert_eq!(
        health_findings(&tightened)
            .into_iter()
            .map(|(_, _, code, _)| code)
            .collect::<Vec<_>>(),
        [OVERSIZED, DENSE, OVERSIZED, DENSE]
    );

    repo.config(json!({ "prompt_health": { "max_json_line_chars": 999 } }));
    assert!(health_findings(&repo.lint(None, false)).is_empty());
    let trusted = repo.lint(None, true);
    assert_eq!(health_findings(&trusted), expected);
    assert_eq!(trusted.untrusted_config_overrides(), ["lint.prompt_health"]);

    repo.config(json!({
        "prompt_health": {
            "max_bytes": 0, "max_lines": "500", "max_prose_chars": 1.5,
            "min_duplicate_files": 1, "unknown_threshold": 2
        }
    }));
    let invalid = repo.lint(None, false);
    assert!(!invalid.ok());
    assert_eq!(
        invalid
            .findings()
            .iter()
            .filter(|finding| finding.code() == "lint-config-invalid")
            .count(),
        5
    );
}

#[test]
fn invalid_utf8_and_empty_prompts_do_not_produce_health_findings() {
    let mut repo = Fixture::new();
    repo.prompt("empty", []);
    repo.prompt("invalid", [0xff, 0xfe, 0x00]);
    let result = repo.lint(None, false);
    assert!(health_findings(&result).is_empty());
    assert!(result
        .findings()
        .iter()
        .any(|finding| finding.code() == "file-not-utf8"));
}
