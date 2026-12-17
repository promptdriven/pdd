//! Native unit & integration tests for `pdd-core` and `pdd-infra`:
//! - First-4KiB header ownership parser skipping nested Markdown fences
//! - `pdd.json` Feature Map `verify.paths` validation, glob matching & capability probes
//! - `pdd status` offline overview (`pdd.status.v1`)
//! - Secret redaction (`ghp_`, `gho_`, `sk-`, `Bearer`, `AIza`, private keys).

use pdd_core::graph::facts::is_lintable_story_path;
use pdd_core::ownership::header_entries;
use pdd_core::status::{format_status_text, inspect_status};
use pdd_core::verify_paths::{
    detect_host_capabilities, is_production_surface_file, load_verify_config, match_verify_paths,
    parse_verify_config, VerifyLoadStatus,
};
use pdd_infra::redact::redact_secrets;
use serde_json::json;
use std::collections::HashMap;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

fn init_git_repo(dir: &Path) {
    for args in [
        &["init", "-q", "-b", "main"][..],
        &["config", "user.email", "test@example.com"][..],
        &["config", "user.name", "Test User"][..],
    ] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .unwrap()
            .success());
    }
}

#[test]
fn header_parser_extracts_prompt_headers_and_skips_markdown_fences() {
    let valid_sha = "deadbeef".repeat(8);
    let code = format!(
        "// Generated from prompts/calc.prompt.md (sha256: {valid_sha})\nexport const x = 1;\n"
    );
    let entries = header_entries(&code);
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].prompt(), "prompts/calc.prompt.md");
    assert_eq!(entries[0].sha256(), Some(valid_sha.as_str()));

    let plain = "// Prompt: prompts/calc.prompt.md\nexport const y = 2;\n";
    let plain_entries = header_entries(plain);
    assert_eq!(plain_entries.len(), 1);
    assert_eq!(plain_entries[0].prompt(), "prompts/calc.prompt.md");
    assert_eq!(plain_entries[0].sha256(), None);

    let short_hash =
        "// Generated from prompts/calc.prompt.md (sha256: deadbeef)\nexport const z = 3;\n";
    assert!(
        header_entries(short_hash).is_empty(),
        "truncated non-64-hex sha256 header must not match"
    );

    let fenced_doc = "# Guide\n\n```js\n// Prompt: prompts/fake.prompt.md\n```\n\nReal body.\n";
    let fenced_entries = header_entries(fenced_doc);
    assert!(
        fenced_entries.is_empty(),
        "fenced example headers must not be parsed as ownership"
    );
}

#[test]
fn verify_paths_schema_matching_and_capabilities() {
    let raw = json!({
        "verify": {
            "test": "cargo test",
            "paths": [
                { "id": "cli", "name": "CLI", "when": ["src/cli/**/*.rs"], "run": "cargo test -p pdd-cli" },
                { "id": "ui", "name": "UI", "when": ["src/ui/**"], "run": "cargo test -p ui", "needs": ["browser", "custom:gpu"] }
            ]
        }
    });
    let cfg = parse_verify_config(Some(&raw), "pdd.json");
    assert!(cfg.is_configured());
    assert!(cfg.errors().is_empty());
    assert_eq!(cfg.paths().len(), 2);

    assert!(is_production_surface_file("src/cli/main.rs"));
    assert!(!is_production_surface_file("docs/readme.md"));

    let matched = match_verify_paths(
        &cfg,
        &[
            "src/cli/main.rs".to_string(),
            "src/unmapped/worker.rs".to_string(),
            "docs/readme.md".to_string(),
        ],
    );
    assert_eq!(matched.matched().len(), 1);
    assert_eq!(matched.matched()[0].recipe().id(), "cli");
    assert_eq!(matched.unmapped_surfaces(), &["src/unmapped/worker.rs"]);

    let mut env = HashMap::new();
    env.insert(
        "PDD_CAPABILITIES".to_string(),
        "custom:gpu,!browser".to_string(),
    );
    let caps = detect_host_capabilities(
        &["browser".to_string(), "custom:gpu".to_string()],
        Some(&env),
    );
    assert_eq!(caps.checked().get("custom:gpu"), Some(&true));
    assert_eq!(caps.checked().get("browser"), Some(&false));
    assert_eq!(
        caps.missing_for(&["browser".to_string(), "custom:gpu".to_string()]),
        vec!["browser"]
    );
}

#[test]
fn status_overview_and_secret_redaction_cover_all_secret_classes() {
    let tmp = tempdir().unwrap();
    init_git_repo(tmp.path());
    fs::create_dir_all(tmp.path().join("prompts")).unwrap();
    fs::create_dir_all(tmp.path().join("src")).unwrap();
    fs::write(
        tmp.path().join("prompts/app.prompt.md"),
        "# App\n\nRules.\n",
    )
    .unwrap();
    fs::write(
        tmp.path().join("src/app.rs"),
        "// Prompt: prompts/app.prompt.md\npub fn run() {}\n",
    )
    .unwrap();
    fs::write(
        tmp.path().join("CLAUDE.md"),
        "<!-- pdd:start -->\nPDD block\n<!-- pdd:end -->\n",
    )
    .unwrap();
    for args in [&["add", "-A"][..], &["commit", "-q", "-m", "init"][..]] {
        assert!(Command::new("git")
            .args(args)
            .current_dir(tmp.path())
            .status()
            .unwrap()
            .success());
    }

    let view = inspect_status(tmp.path(), &[], false).expect("inspect_status");
    assert!(view.has_pdd_block());
    assert!(view.discovery_warnings().is_empty());
    let serialized = serde_json::to_value(&view).unwrap();
    assert_eq!(serialized["schema_version"], "pdd.status.v1");
    assert_eq!(serialized["prompts"].as_array().unwrap().len(), 1);
    assert_eq!(serialized["counts"]["discovery_warnings"], 0);
    assert_eq!(serialized["counts"]["warnings"], 0);
    assert_eq!(serialized["discovery_warnings"], serde_json::json!([]));
    let summary_text = format_status_text(&view);
    assert!(summary_text.contains("PDD status: 1 prompt"));
    assert!(summary_text.contains("Repo init: ready (CLAUDE.md)"));
    assert!(!summary_text.contains("Discovery warnings"));

    // Add an untested Story to trigger a real discovery warning and verify both JSON and text output.
    fs::create_dir_all(tmp.path().join("user_stories")).unwrap();
    fs::write(
        tmp.path().join("user_stories/untested.md"),
        "# Untested story\n\n## Acceptance criteria\n\n1. Works.\n",
    )
    .unwrap();
    let warned_view = inspect_status(tmp.path(), &[], false).expect("warned status");
    assert_eq!(warned_view.discovery_warnings().len(), 1);
    let warned_json = serde_json::to_value(&warned_view).unwrap();
    assert_eq!(warned_json["counts"]["discovery_warnings"], 1);
    assert_eq!(warned_json["counts"]["warnings"], 1);
    assert_eq!(
        warned_json["discovery_warnings"].as_array().unwrap().len(),
        1
    );
    let warned_text = format_status_text(&warned_view);
    assert!(
        warned_text.contains("Discovery warnings (1):"),
        "{warned_text}"
    );
    assert!(
        warned_text.contains("user_stories/untested.md"),
        "{warned_text}"
    );
    assert!(
        warned_text.contains("(run pdd lint for full prompt/Story warnings)"),
        "{warned_text}"
    );

    // P1: `status --changed` stays concise and does not prepend the repo summary or discovery warnings.
    let changed_view = inspect_status(tmp.path(), &[], true).expect("changed status");
    let changed_text = format_status_text(&changed_view);
    assert!(
        changed_text.contains("pdd status --changed (working-tree)"),
        "{changed_text}"
    );
    assert!(
        !changed_text.contains("PDD status:"),
        "status --changed must not prepend overview header:\n{changed_text}"
    );
    assert!(
        !changed_text.contains("Discovery warnings"),
        "status --changed must not prepend discovery warnings:\n{changed_text}"
    );

    let owned_view =
        inspect_status(tmp.path(), &["src/app.rs".to_string()], false).expect("owned status");
    assert!(format_status_text(&owned_view).contains("prompts/app.prompt.md"));

    // Secret redaction covers ghp_, gho_, sk-, Bearer, AIza, PEM private keys
    let sample = concat!(
        "ghp_1234567890abcdef1234567890abcdef1234 ",
        "gho_abcdef1234567890abcdef1234567890abcd ",
        "sk-proj-abcdefghijklmnopqrstuvwxyz123456 ",
        "Authorization: Bearer super_secret_bearer_token_value ",
        "AIzaSyDummyGoogleApiKeyValue1234567890123 ",
        "-----BEGIN PRIVATE KEY-----\nMIIEvQIBADANBgkqhkiG9w0BAQEFAASCBKcw\n-----END PRIVATE KEY-----"
    );
    let redacted = redact_secrets(sample, &[]);
    for (idx, pattern) in [
        "ghp_1234567890",
        "gho_abcdef1234",
        "sk-proj-abcdef",
        "super_secret_bearer_token_value",
        "AIzaSyDummyGoogleApiKey",
        "MIIEvQIBADANBgkqhkiG9w0BAQEFAASCBKcw",
    ]
    .iter()
    .enumerate()
    {
        assert!(
            !redacted.contains(pattern),
            "redaction fixture #{idx} was not masked"
        );
    }
}

#[test]
fn load_verify_config_absent_under_non_english_locale_and_non_ascii_paths() {
    struct EnvRestore {
        key: &'static str,
        prev: Option<std::ffi::OsString>,
    }
    impl Drop for EnvRestore {
        fn drop(&mut self) {
            match &self.prev {
                Some(v) => std::env::set_var(self.key, v),
                None => std::env::remove_var(self.key),
            }
        }
    }

    let tmp = tempdir().unwrap();
    init_git_repo(tmp.path());
    fs::create_dir_all(tmp.path().join("docs")).unwrap();
    fs::write(tmp.path().join("docs/设计.md"), "# 设计\n").unwrap();
    assert!(Command::new("git")
        .args(["add", "."])
        .current_dir(tmp.path())
        .status()
        .unwrap()
        .success());
    assert!(Command::new("git")
        .args(["commit", "-q", "-m", "init without pdd.json"])
        .current_dir(tmp.path())
        .status()
        .unwrap()
        .success());

    let _guard = EnvRestore {
        key: "LANG",
        prev: std::env::var_os("LANG"),
    };
    std::env::set_var("LANG", "de_DE.UTF-8");

    let loaded = load_verify_config(tmp.path(), Some("HEAD"));
    assert_eq!(
        loaded.load_status(),
        &VerifyLoadStatus::Absent,
        "missing pdd.json on base ref must be Absent even under LANG=de_DE.UTF-8"
    );

    // Non-ASCII repo paths must never panic in story/status inspection.
    assert!(!is_lintable_story_path("docs/设计.md"));
    assert!(is_lintable_story_path("user_stories/设计.md"));
    let view = inspect_status(tmp.path(), &[], false).expect("status handles non-ASCII paths");
    let view_json = serde_json::to_value(&view).unwrap();
    assert_eq!(view_json["prompts"].as_array().unwrap().len(), 0);
}
