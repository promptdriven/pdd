//! Regression tests for promptdriven/pdd#3959:
//! 1. `pdd lint --local` remains a working compatibility alias while emitting a stderr deprecation
//!    notice without corrupting `--json` stdout.
//! 2. `--base REF` is documented in `pdd lint --help`, `docs/cli.md`, and shell completions,
//!    implies `--diff`, and rejects conflicting `--diff BASE --base REF`.
//! 3. `pdd status` clearly labels and displays discovery warnings in both human and `--json`
//!    output (preserving `counts.warnings` alongside `counts.discovery_warnings` and
//!    `discovery_warnings[]`).

use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

const LOCAL_DEPRECATION_NOTE: &str =
    "Note: --local is deprecated; plain 'pdd lint' is offline by default.\n";

struct Repo {
    dir: TempDir,
    home: TempDir,
}

impl Repo {
    fn new(files: &[(&str, &str)]) -> Self {
        let repo = Self {
            dir: tempfile::tempdir().unwrap(),
            home: tempfile::tempdir().unwrap(),
        };
        repo.git(&["init", "-q", "-b", "main"]);
        for (rel, content) in files {
            repo.write(rel, content);
        }
        if !files.is_empty() {
            repo.commit("init");
        }
        repo
    }

    fn root(&self) -> PathBuf {
        fs::canonicalize(self.dir.path()).unwrap()
    }

    fn write(&self, rel: &str, content: &str) {
        let full = self.root().join(rel);
        fs::create_dir_all(full.parent().unwrap()).unwrap();
        fs::write(full, content).unwrap();
    }

    fn git(&self, args: &[&str]) -> String {
        let out = Command::new("git")
            .args(["-c", "commit.gpgsign=false"])
            .args(args)
            .current_dir(self.dir.path())
            .env("HOME", self.home.path())
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_AUTHOR_NAME", "Test")
            .env("GIT_AUTHOR_EMAIL", "test@example.invalid")
            .env("GIT_COMMITTER_NAME", "Test")
            .env("GIT_COMMITTER_EMAIL", "test@example.invalid")
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "git {args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    }

    fn commit(&self, msg: &str) {
        self.git(&["add", "-A"]);
        self.git(&["commit", "-qm", msg]);
    }

    fn pdd(&self, args: &[&str]) -> (i32, String, String) {
        self.pdd_in(&self.root(), args)
    }

    fn pdd_in(&self, cwd: &Path, args: &[&str]) -> (i32, String, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(cwd)
            .env("HOME", self.home.path())
            .env("PDD_STATE_DIR", self.home.path().join("state"))
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PDD_RUNTIME_URL", "invalid")
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env_remove("CI")
            .env_remove("GITHUB_ACTIONS")
            .output()
            .unwrap();
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
}

#[test]
fn lint_local_emits_deprecation_notice_on_stderr_and_keeps_json_stdout_clean() {
    let repo = Repo::new(&[(
        "prompts/app.prompt.md",
        "# App\n\nCompute totals in integer cents.\n\n## Dependencies\n\nNone.\n",
    )]);

    // Plain `pdd lint` stays silent on stderr.
    let (plain_code, plain_out, plain_err) = repo.pdd(&["lint"]);
    assert_eq!((plain_code, plain_err.as_str()), (0, ""));
    assert!(plain_out.contains("Lint OK: 1 prompt"), "{plain_out}");

    // `pdd lint --local` still succeeds with identical stdout, plus the stderr deprecation note.
    let (local_code, local_out, local_err) = repo.pdd(&["lint", "--local"]);
    assert_eq!(local_code, 0);
    assert_eq!(local_out, plain_out);
    assert_eq!(local_err, LOCAL_DEPRECATION_NOTE);

    // `pdd lint --local --json` keeps stdout strictly valid JSON and sends the notice to stderr.
    let (json_code, json_out, json_err) = repo.pdd(&["lint", "--local", "--json"]);
    assert_eq!(json_code, 0);
    assert_eq!(json_err, LOCAL_DEPRECATION_NOTE);
    let doc: Value = serde_json::from_str(&json_out)
        .unwrap_or_else(|e| panic!("stdout must stay valid JSON: {e}\n{json_out}"));
    assert_eq!(doc["schema_version"], "pdd.local-lint.v1");
    assert_eq!(doc["ok"], true);
    assert_eq!(doc["exit_code"], 0);
    assert_eq!(doc["local_only"], true);

    // When a lint error occurs under `--local`, both deprecation notice and error appear cleanly,
    // and `--local --json` still keeps stdout strictly valid JSON.
    repo.write(
        "prompts/broken.prompt.md",
        "# Broken\n\n## Dependencies\n\n- [Missing](missing.prompt.md)\n",
    );
    let (err_code, err_out, err_stderr) = repo.pdd(&["lint", "--local"]);
    assert_eq!(err_code, 1);
    assert!(err_out.contains("Lint FAILED:"), "{err_out}");
    assert!(
        err_stderr.starts_with(LOCAL_DEPRECATION_NOTE),
        "{err_stderr}"
    );
    assert!(
        err_stderr.contains("[broken-dependency-link]"),
        "{err_stderr}"
    );

    let (err_json_code, err_json_out, err_json_stderr) = repo.pdd(&["lint", "--local", "--json"]);
    assert_eq!(err_json_code, 1);
    assert_eq!(err_json_stderr, LOCAL_DEPRECATION_NOTE);
    let err_doc: Value = serde_json::from_str(&err_json_out)
        .unwrap_or_else(|e| panic!("error JSON stdout must stay valid JSON: {e}\n{err_json_out}"));
    assert_eq!(err_doc["ok"], false);
    assert_eq!(err_doc["exit_code"], 1);
    assert!(!err_doc["problems"].as_array().unwrap().is_empty());
}

#[test]
fn lint_base_is_documented_in_help_and_completion_and_scopes_diff_lint() {
    let repo = Repo::new(&[
        (
            "prompts/clean.prompt.md",
            "# Clean\n\nCompute totals.\n\n## Dependencies\n\nNone.\n",
        ),
        (
            "prompts/legacy-broken.prompt.md",
            "# Legacy\n\n## Dependencies\n\n- [Gone](gone.prompt.md)\n",
        ),
    ]);

    // `pdd lint --help` documents `--base REF` while keeping `--local` and `--remote` hidden.
    let (help_code, help_out, help_err) = repo.pdd(&["lint", "--help"]);
    assert_eq!((help_code, help_err.as_str()), (0, ""));
    assert!(help_out.contains("[--base REF]"), "{help_out}");
    assert!(!help_out.contains("--local"), "{help_out}");
    assert!(!help_out.contains("--remote"), "{help_out}");

    // Shell completions publish `--base` for `lint`.
    for shell in ["bash", "zsh"] {
        let (comp_code, comp_out, comp_err) = repo.pdd(&["completion", shell]);
        assert_eq!((comp_code, comp_err.as_str()), (0, ""));
        let lint_line = comp_out
            .lines()
            .find(|line| line.trim_start().starts_with("lint)"))
            .unwrap_or_else(|| panic!("missing lint completion row in {shell}"));
        assert!(lint_line.contains("--base"), "{shell}: {lint_line}");
    }

    // Create a feature branch that edits only the clean prompt.
    repo.git(&["checkout", "-qb", "feature/clean-edit"]);
    repo.write(
        "prompts/clean.prompt.md",
        "# Clean\n\nCompute totals in integer cents.\n\n## Dependencies\n\nNone.\n",
    );
    repo.commit("edit clean prompt");

    // Both `--diff --base main` and `--base main` (implying `--diff`) scope strictly to the diff
    // and ignore untouched `prompts/legacy-broken.prompt.md`.
    for args in [
        &["lint", "--diff", "--base", "main", "--json"][..],
        &["lint", "--base", "main", "--json"][..],
        &["lint", "--diff", "main", "--base", "main", "--json"][..],
    ] {
        let (code, out, err) = repo.pdd(args);
        assert_eq!((code, err.as_str()), (0, ""), "args={args:?}\n{out}");
        let doc: Value = serde_json::from_str(&out).unwrap();
        assert_eq!(doc["ok"], true, "args={args:?}\n{out}");
        assert_eq!(doc["counts"]["prompts"], 1, "args={args:?}\n{out}");
    }

    // Conflicting `--diff` and `--base` refs fail closed with exit 2.
    let (conflict_code, conflict_out, conflict_err) =
        repo.pdd(&["lint", "--diff", "main", "--base", "HEAD"]);
    assert_eq!((conflict_code, conflict_out.as_str()), (2, ""));
    assert!(
        conflict_err.contains("not two different refs"),
        "{conflict_err}"
    );

    // Invalid explicit `--base` ref exits 2.
    let (bad_code, _, bad_err) = repo.pdd(&["lint", "--base", "no-such-branch-ref"]);
    assert_eq!(bad_code, 2);
    assert!(bad_err.contains("no-such-branch-ref"), "{bad_err}");

    // `--no-git --base main` fails closed with exit 2 because `--base` implies `--diff`.
    let (nogit_code, _, nogit_err) = repo.pdd(&["lint", "--no-git", "--base", "main"]);
    assert_eq!(nogit_code, 2);
    assert!(nogit_err.contains("--no-git"), "{nogit_err}");
}

#[test]
fn status_reports_discovery_warnings_explicitly_in_text_and_json_and_caps_large_lists() {
    let repo = Repo::new(&[
        // Prompt without a `# Title` creates a `pdd lint` warning, NOT a discovery warning.
        ("prompts/no-title.prompt.md", "Compute tax in cents.\n"),
        (
            "user_stories/alpha.md",
            "# Alpha\n\n## Acceptance criteria\n\n1. Alpha works.\n",
        ),
        (
            "tests/orphan-case.json",
            "{\"schema_version\":\"pdd.scenario.short.v1\",\"steps\":[]}\n",
        ),
    ]);

    let (json_code, json_out, json_err) = repo.pdd(&["status", "--json"]);
    assert_eq!((json_code, json_err.as_str()), (0, ""));
    let status_doc: Value = serde_json::from_str(&json_out).unwrap();
    let disc_warnings = status_doc["discovery_warnings"].as_array().unwrap();
    assert_eq!(disc_warnings.len(), 2, "{status_doc}");
    assert_eq!(status_doc["counts"]["discovery_warnings"], 2);
    assert_eq!(status_doc["counts"]["warnings"], 2);
    assert!(
        disc_warnings
            .iter()
            .any(|w| w.as_str().unwrap_or("").contains("user_stories/alpha.md")),
        "{status_doc}"
    );
    assert!(
        disc_warnings
            .iter()
            .any(|w| w.as_str().unwrap_or("").contains("orphan")),
        "{status_doc}"
    );

    // Human-readable `pdd status` prints the exact discovery warnings and points to `pdd lint`.
    let (text_code, text_out, text_err) = repo.pdd(&["status"]);
    assert_eq!((text_code, text_err.as_str()), (0, ""));
    assert!(text_out.contains("Discovery warnings (2):"), "{text_out}");
    assert!(text_out.contains("user_stories/alpha.md"), "{text_out}");
    assert!(text_out.contains("orphan"), "{text_out}");
    assert!(
        text_out.contains("(run pdd lint for full prompt/Story warnings)"),
        "{text_out}"
    );

    // Add 22 more untested Stories so total discovery warnings exceed the 20-line human cap.
    for i in 1..=22 {
        repo.write(
            &format!("user_stories/extra-{i:02}.md"),
            &format!("# Extra {i}\n\n## Acceptance criteria\n\n1. Works {i}.\n"),
        );
    }
    repo.commit("add extra stories");

    let (big_json_code, big_json_out, big_json_err) = repo.pdd(&["status", "--json"]);
    assert_eq!((big_json_code, big_json_err.as_str()), (0, ""));
    let big_doc: Value = serde_json::from_str(&big_json_out).unwrap();
    let total = big_doc["discovery_warnings"].as_array().unwrap().len();
    assert_eq!(total, 24, "{big_doc}");
    assert_eq!(big_doc["counts"]["discovery_warnings"], 24);
    assert_eq!(big_doc["counts"]["warnings"], 24);

    let (big_text_code, big_text_out, big_text_err) = repo.pdd(&["status"]);
    assert_eq!((big_text_code, big_text_err.as_str()), (0, ""));
    assert!(
        big_text_out.contains("Discovery warnings (24):"),
        "{big_text_out}"
    );
    assert!(
        big_text_out.contains("... +4 more (run pdd status --json for all 24 discovery warnings)"),
        "{big_text_out}"
    );
    assert!(
        big_text_out.contains("(run pdd lint for full prompt/Story warnings)"),
        "{big_text_out}"
    );
}
