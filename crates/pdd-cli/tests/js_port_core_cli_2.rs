//! Ports of the JS `pdd status --changed/--check` and `pdd owner` tests
//! (test/update-sync*.test.mjs, test/file-owner.test.mjs) to the Rust CLI, plus the
//! binary-level parts of the scenario/discovery and prove ports.
//! Each test drives the real `pdd` binary in a temp Git repo with a temp HOME,
//! or calls the public `pdd_core` API for pure helpers.
//! Part 2 of the tests ported from JS; shared helpers are repeated in each part.
#![allow(dead_code, unused_imports)]

#[path = "parity/mock_lint.rs"]
mod mock_lint;
#[path = "../../test-support/executable.rs"]
mod test_executable;

use pdd_core::ownership::changed_map::reminder_for_module;
use pdd_core::ownership::git_diff::extract_diff_summary;
use pdd_core::ownership::{
    find_test_prompt_violations, header_entries, header_hash_state, header_prompts,
    is_test_owned_path, is_test_prompt_path, module_content_hash, prompt_claims,
    prompt_header_hash, update_header_hash,
};
use pdd_infra::glob_regex::sha256_hex;
use serde_json::{json, Value};
use std::fs;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

const HEX: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

struct Repo {
    dir: TempDir,
    home: TempDir,
}

impl Repo {
    fn new(files: &[(&str, &str)]) -> Repo {
        let repo = Repo {
            dir: tempfile::tempdir().unwrap(),
            home: tempfile::tempdir().unwrap(),
        };
        repo.git(&["init", "-q", "-b", "main"]);
        for (rel, text) in files {
            repo.write(rel, text);
        }
        if !files.is_empty() {
            repo.commit("init");
        }
        repo
    }

    fn root(&self) -> PathBuf {
        fs::canonicalize(self.dir.path()).unwrap()
    }

    fn path(&self, rel: &str) -> PathBuf {
        self.root().join(rel)
    }

    fn write(&self, rel: &str, text: &str) {
        let full = self.path(rel);
        fs::create_dir_all(full.parent().unwrap()).unwrap();
        fs::write(full, text).unwrap();
    }

    fn rm(&self, rel: &str) {
        fs::remove_file(self.path(rel)).unwrap();
    }

    fn link(&self, target: &str, rel: &str) {
        symlink(self.path(target), self.path(rel)).unwrap();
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

    fn pdd(&self, args: &[&str]) -> (i32, String, String) {
        self.pdd_in(&self.root(), args)
    }

    fn code(&self, args: &[&str]) -> i32 {
        self.pdd(args).0
    }

    /// Runs `pdd <args>`, asserts the exit code, and returns the `changed_map` object.
    fn map(&self, args: &[&str], want: i32) -> Value {
        let (code, out, err) = self.pdd(args);
        assert_eq!(code, want, "pdd {args:?}\nstdout: {out}\nstderr: {err}");
        let doc: Value = serde_json::from_str(&out).unwrap_or_else(|e| panic!("{e}: {out}"));
        assert_eq!(doc["schema_version"], "pdd.status.v1");
        assert_eq!(doc["changed_map"]["schema_version"], "pdd.changed-map.v1");
        doc["changed_map"].clone()
    }
}

fn by_path<'a>(map: &'a Value, path: &str) -> &'a Value {
    map["modules"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["path"] == path)
        .unwrap_or_else(|| panic!("module {path} missing: {map}"))
}

fn legacy(prompt: &str, hash: &str, body: &str) -> String {
    format!("// Generated from {prompt} (sha256: {hash}).\n{body}")
}

// ---------------------------------------------------------------- status --changed

// ---------------------------------------------------------------- pdd owner

#[test]
fn owner_prints_text_and_json_and_refuses_paths_outside_the_repo() {
    let repo = Repo::new(&[
        ("prompts/a.prompt.md", "# A\n\nOwn `src/a.mjs`.\n"),
        ("prompts/b.prompt.md", "# B\n"),
        (
            "src/b.mjs",
            "#!/usr/bin/env node\n// Generated from prompts/b.prompt.md.\n",
        ),
        ("src/a.mjs", "export {};\n"),
    ]);
    let (code, out, err) = repo.pdd(&["owner", "src/b.mjs", "src/a.mjs", "docs/none.md"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(
        out,
        "src/b.mjs: prompts/b.prompt.md (header)\n\
         src/a.mjs: no owner\n  named only in the opening sentence of prompts/a.prompt.md; add a // Prompt: header\n\
         docs/none.md: no owner\n"
    );

    let (code, out, err) = repo.pdd_in(&repo.path("src"), &["owner", "b.mjs", "--json"]);
    assert_eq!(code, 0, "{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(doc["schema_version"], "pdd.owner.v1");
    let row = &doc["files"][0];
    assert_eq!(row["path"], "src/b.mjs");
    assert_eq!(row["owners"], json!(["prompts/b.prompt.md"]));
    assert_eq!(row["source"], "header");
    assert_eq!(row["certain"], true);
    assert_eq!(
        row["headers"],
        json!([{"prompt": "prompts/b.prompt.md", "sha256": null, "expected": prompt_header_hash("# B\n"), "state": "none", "legacy": false}])
    );

    let outside_file = std::env::temp_dir().join("x.mjs");
    let outside_file = outside_file.to_str().unwrap();
    for bad in ["../outside.mjs", ".", outside_file] {
        let (code, out, err) = repo.pdd(&["owner", bad]);
        assert_eq!(code, 2, "{bad}");
        assert_eq!(out, "");
        assert_eq!(
            err,
            format!("{bad} is not a file path inside this repository.\n")
        );
    }
    assert_eq!(repo.code(&["owner"]), 2, "PATH is required");
    let non_git = tempfile::tempdir().unwrap();
    let (code, out, err) = repo.pdd_in(non_git.path(), &["owner", "x.mjs"]);
    assert_eq!((code, out.as_str()), (2, ""));
    assert!(
        err.contains("pdd owner needs a Git repository") && err.contains("git init"),
        "{err}"
    );
}

#[test]
fn owner_only_headers_own_files_and_other_matches_are_advisory_notes() {
    let prose = |names: &str| {
        format!("named only in the opening sentence of {names}; add a // Prompt: header")
    };
    let mut files: Vec<(String, String)> = ["a", "b", "c"]
        .iter()
        .map(|n| {
            (
                format!("prompts/{n}.prompt.md"),
                format!("# {n}\n\nOwn `src/{n}.mjs` and `src/shared.mjs`.\n"),
            )
        })
        .collect();
    for (p, t) in [
        (
            "src/b.mjs",
            "// Generated from prompts/b.prompt.md.\n".into(),
        ),
        (
            "src/ordered.mjs",
            "// Generated from prompts/b.prompt.md.\n// Generated from prompts/a.prompt.md.\n"
                .into(),
        ),
        (
            "src/two.mjs",
            "// Generated from prompts/c.prompt.md.\n# Generated from prompts/b.prompt.md.\n"
                .into(),
        ),
        (
            "src/dangling.mjs",
            "// Generated from prompts/none.prompt.md.\n".into(),
        ),
        (
            "prompts/cli/verify-token.prompt.md",
            "# Verify token\n\nChecks bearer tokens.\n".into(),
        ),
        (
            "src/verify-token.mjs",
            "export const verifyToken = () => true;\n".into(),
        ),
        ("prompts/index.prompt.md", "# Index\n".into()),
        ("src/x/index.mjs", "export const a = 1;\n".into()),
        ("src/y/index.mjs", "export const b = 2;\n".into()),
    ] {
        files.push((p.to_string(), t));
    }
    let refs: Vec<(&str, &str)> = files
        .iter()
        .map(|(a, b)| (a.as_str(), b.as_str()))
        .collect();
    let repo = Repo::new(&refs);

    let row = |path: &str, owners: &[&str], source: Option<&str>, certain: bool, note: &str| json!({"path": path, "owner": owners.first(), "owners": owners, "source": source, "certain": certain, "note": note});
    let query = [
        "src/b.mjs",
        "src/ordered.mjs",
        "src/two.mjs",
        "src/a.mjs",
        "src/shared.mjs",
        "src/dangling.mjs",
        "docs/x.md",
        "src/b.mjs",
        "src/verify-token.mjs",
        "src/x/index.mjs",
    ];
    let mut args = vec!["owner", "--json"];
    args.extend(query);
    let (code, out, err) = repo.pdd(&args);
    assert_eq!(code, 0, "{err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    let got: Vec<Value> = doc["files"]
        .as_array()
        .unwrap()
        .iter()
        .map(|f| {
            let mut f = f.clone();
            f.as_object_mut().unwrap().remove("headers");
            f
        })
        .collect();
    let not_visible = |p: &str| format!("names {p}, which is not a Git-visible prompt");
    assert_eq!(
        got,
        vec![
            row("src/b.mjs", &["prompts/b.prompt.md"], Some("header"), true, ""),
            row("src/ordered.mjs", &["prompts/b.prompt.md", "prompts/a.prompt.md"], Some("header"), true, ""),
            row("src/two.mjs", &["prompts/c.prompt.md", "prompts/b.prompt.md"], Some("header"), true, ""),
            row("src/a.mjs", &[], None, true, &prose("prompts/a.prompt.md")),
            row("src/shared.mjs", &[], None, true, &prose("prompts/a.prompt.md, prompts/b.prompt.md, prompts/c.prompt.md")),
            row("src/dangling.mjs", &["prompts/none.prompt.md"], Some("header"), false, &not_visible("prompts/none.prompt.md")),
            row("docs/x.md", &[], None, true, ""),
            row("src/verify-token.mjs", &[], None, true, "matched by file name to prompts/cli/verify-token.prompt.md; add a // Prompt: header"),
            row("src/x/index.mjs", &[], None, true, ""),
        ]
    );
}

#[test]
fn owner_reads_headers_in_first_4kib() {
    let cut = "// Generated from prompts/cut-header.prompt.md";
    let repo = Repo::new(&[
        ("prompts/bound.prompt.md", "# Bound\n"),
        ("prompts/late.prompt.md", "# Late\n"),
        ("src/late.mjs", &format!("{}// Generated from prompts/late.prompt.md (sha256: {HEX}).\nexport const x = 1;\n", "// license\n".repeat(11))),
        ("src/bound.mjs", "// Prompt: prompts/bound.prompt.md\n\nexport {};\n"),
        ("prompts/cut-header.prompt.md", "# Cut\n"),
        ("src/cut.mjs", &format!("{}\n{cut} (sha256: {HEX}).\n", " ".repeat(4096 - cut.len() - 1))),
    ]);
    let summary = |repo: &Repo, paths: &[&str]| -> Vec<(Value, Value, Value)> {
        let mut args = vec!["owner", "--json"];
        args.extend(paths);
        let (_, out, _) = repo.pdd(&args);
        let doc: Value = serde_json::from_str(&out).unwrap();
        doc["files"]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| (f["path"].clone(), f["owner"].clone(), f["certain"].clone()))
            .collect()
    };
    assert_eq!(
        summary(&repo, &["src/late.mjs", "src/bound.mjs", "src/cut.mjs"]),
        vec![
            (
                json!("src/late.mjs"),
                json!("prompts/late.prompt.md"),
                json!(true)
            ),
            (
                json!("src/bound.mjs"),
                json!("prompts/bound.prompt.md"),
                json!(true)
            ),
            (json!("src/cut.mjs"), Value::Null, json!(true)),
        ]
    );
}

#[test]
fn owner_shows_each_header_hash_that_is_not_current() {
    let prompt = "# A\n\nOwn `src/a.mjs`.\n";
    let hash = prompt_header_hash(prompt);
    let repo = Repo::new(&[
        ("prompts/a.prompt.md", prompt),
        (
            "src/ok.mjs",
            &format!("// Prompt: prompts/a.prompt.md sha256={hash}\n"),
        ),
        (
            "src/stale.mjs",
            &format!("// Generated from prompts/a.prompt.md (sha256: {HEX}).\n"),
        ),
        ("src/bare.mjs", "// Prompt: prompts/a.prompt.md\n"),
        (
            "src/gone.mjs",
            &format!("// Generated from prompts/gone.prompt.md (sha256: {HEX}).\n"),
        ),
    ]);
    let (code, out, err) = repo.pdd(&[
        "owner",
        "src/ok.mjs",
        "src/stale.mjs",
        "src/bare.mjs",
        "src/gone.mjs",
    ]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(
        out,
        format!(
            "src/ok.mjs: prompts/a.prompt.md (header)\n\
             src/stale.mjs: prompts/a.prompt.md (header)\n  prompts/a.prompt.md header hash is stale ({HEX}); current is {hash}\n\
             src/bare.mjs: prompts/a.prompt.md (header)\n\
             src/gone.mjs: prompts/gone.prompt.md (header, not certain: treat as owned)\n  names prompts/gone.prompt.md, which is not a Git-visible prompt\n"
        )
    );
    let (_, out, _) = repo.pdd(&["owner", "src/stale.mjs", "--json"]);
    let doc: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        doc["files"][0]["headers"],
        json!([{"prompt": "prompts/a.prompt.md", "sha256": HEX, "expected": hash, "state": "stale", "legacy": false}])
    );
}

#[test]
fn owner_flags_test_prompts_and_test_file_claims_without_following_symlinks() {
    for (path, want) in [
        ("prompts/tests/foo.prompt.md", true),
        ("prompts/foo.test.prompt.md", true),
        ("test/foo.prompt.md", true),
        ("test/fixtures/foo.prompt.md", false),
        ("prompts/cli/foo.prompt.md", false),
    ] {
        assert_eq!(is_test_prompt_path(path), want, "{path}");
    }
    for bad in [
        "../outside.test.mjs",
        "/tmp/secret.test.mjs",
        "test/../../outside.mjs",
        ".git/hooks/pre-commit.test.sh",
        "prompts/foo.prompt.md",
        "",
    ] {
        assert!(!is_test_owned_path(bad), "{bad}");
    }
    assert!(is_test_owned_path("test/ok.test.mjs"));

    let repo = Repo::new(&[
        ("prompts/prod.prompt.md", "# Prod\n\nOwn `src/prod.mjs`.\n"),
        (
            "prompts/clean.prompt.md",
            "# Clean\n\nOwn `src/clean.mjs`.\n",
        ),
        ("prompts/bound.prompt.md", "# Bound test\n\nVerify suite.\n"),
        (
            "prompts/header.prompt.md",
            "# Header test\n\nVerify suite.\n",
        ),
        (
            "prompts/prose.prompt.md",
            "# Prose test\n\nOwn `src/unit.test.mjs`.\n",
        ),
        ("prompts/tests/bad.prompt.md", "# Bad test prompt\n"),
        ("src/prod.mjs", "// Prompt: prompts/prod.prompt.md\n"),
        ("test/bound.e2e.mjs", "// Prompt: prompts/bound.prompt.md\n"),
        ("tests/header.mjs", "// Prompt: prompts/header.prompt.md\n"),
        (
            "test/mixed.test.mjs",
            "// Prompt: prompts/tests/bad.prompt.md\n// Prompt: prompts/prod.prompt.md\n",
        ),
        ("src/unit.test.mjs", "export {};\n"),
    ]);
    let (code, _, err) = repo.pdd(&["owner", "src/prod.mjs"]);
    assert_eq!((code, err.as_str()), (0, ""));
    let (code, _, err) = repo.pdd(&["owner", "test/bound.e2e.mjs", "tests/header.mjs"]);
    assert_eq!(code, 0);
    for want in [
        "Warning: misplaced prompt owner: test/bound.e2e.mjs is claimed by prompts/bound.prompt.md (header)",
        "Warning: misplaced prompt owner: tests/header.mjs is claimed by prompts/header.prompt.md (header)",
    ] {
        assert!(err.contains(want), "{want}\n{err}");
    }
    let (code, _, err) = repo.pdd(&["owner", "prompts/tests/bad.prompt.md"]);
    assert_eq!(code, 1);
    assert!(
        err.contains("Error: misplaced test prompt: prompts/tests/bad.prompt.md"),
        "{err}"
    );

    // Mixed owners on one test file give both diagnostics.
    let mixed = find_test_prompt_violations(
        &repo.root(),
        &[],
        &["test/mixed.test.mjs".to_string()],
        false,
    );
    assert!(!mixed.ok());
    assert_eq!(mixed.violations().len(), 2);
    for prompt in ["prompts/tests/bad.prompt.md", "prompts/prod.prompt.md"] {
        assert!(
            mixed
                .violations()
                .iter()
                .any(|v| v.message().contains(prompt)),
            "{prompt}"
        );
    }

    // Prose mentions of test files only warn.
    let (code, _, err) = repo.pdd(&[
        "owner",
        "prompts/prose.prompt.md",
        "prompts/clean.prompt.md",
    ]);
    assert_eq!(code, 0);
    assert_eq!(err, "Warning: misplaced prompt owner: prompts/prose.prompt.md claims src/unit.test.mjs. Prompts own production modules, not test files.\n");
    let prose = find_test_prompt_violations(
        &repo.root(),
        &["prompts/prose.prompt.md".to_string()],
        &[],
        false,
    );
    assert!(prose.ok() && prose.violations().is_empty());

    // Out-of-repo, ignored and symlinked test claims are named but never opened.
    let outside = tempfile::tempdir().unwrap();
    fs::write(
        outside.path().join("outside.test.mjs"),
        "// Generated from prompts/leak.prompt.md.\n",
    )
    .unwrap();
    let guarded = Repo::new(&[
        (".gitignore", "test/ignored.test.mjs\n"),
        (
            "prompts/bound.prompt.md",
            "# Bound\n\nOwn `test/prose-absent.test.mjs`.\n",
        ),
        ("prompts/leak.prompt.md", "# Leak\n\nVerify nothing.\n"),
        (
            "test/ignored.test.mjs",
            "// Generated from prompts/leak.prompt.md.\n",
        ),
    ]);
    symlink(
        outside.path().join("outside.test.mjs"),
        guarded.path("test/link.test.mjs"),
    )
    .unwrap();
    let (code, _, err) =
        guarded.pdd(&["owner", "prompts/bound.prompt.md", "prompts/leak.prompt.md"]);
    assert_eq!(code, 0);
    assert_eq!(err, "Warning: misplaced prompt owner: prompts/bound.prompt.md claims test/prose-absent.test.mjs. Prompts own production modules, not test files.\n");
}

// ---------------------------------------------------------------- owner helpers (public API)

#[test]
fn header_prompts_read_every_strict_form_in_the_first_4kib_only() {
    let late = format!(
        "#!/usr/bin/env node\n{}// Generated from prompts/cli/late.prompt.md (sha256: {HEX}).\n",
        "// line\n".repeat(10)
    );
    assert_eq!(header_prompts(&late), ["prompts/cli/late.prompt.md"]);
    let forms = [
        "# Generated from prompts/a.prompt.md.".to_string(),
        "\"\"\"Generated from prompts/b.prompt.md.\"\"\"".into(),
        "<!-- Generated from prompts/c.prompt.md -->".into(),
        " * Generated from prompts/d.prompt.md".into(),
        "// Prompt: prompts/e.prompt.md".into(),
        format!("# Prompt: prompts/f.prompt.md sha256={HEX}"),
        "{/* Prompt: prompts/g.prompt.md */}".into(),
        format!("{{/* Generated from prompts/h.prompt.md (sha256: {HEX}) */}}"),
        "// Generated from prompts/a.prompt.md.".into(),
    ]
    .join("\n");
    let want: Vec<String> = "abcdefgh"
        .chars()
        .map(|c| format!("prompts/{c}.prompt.md"))
        .collect();
    assert_eq!(header_prompts(&forms), want);
    assert!(
        header_prompts("---\ntitle: Docs\nprompt: prompts/page.prompt.md\n---\n# Hello\n")
            .is_empty()
    );
    let cut = "// Generated from prompts/cut.prompt.md";
    for (text, why) in [
        (format!("{}\n// Generated from prompts/far.prompt.md.\n", " ".repeat(4100)), "after 4 KiB"),
        (format!("{}\n{cut} (sha256: {HEX}).\n", " ".repeat(4096 - cut.len() - 1)), "cut by the window"),
        (
            [
                "Generated from the canonical m1_policy prompt.",
                "Prompt: prompts/not-a-comment.prompt.md",
                "const x = \"Generated from prompts/s.prompt.md.\";",
                "// see Generated from prompts/t.prompt.md for details",
                "// Generated from ../outside.prompt.md.",
                "// Generated from /abs/x.prompt.md.",
                "// Generated from prompts/.git/x.prompt.md.",
                &format!("// Generated from prompts/{}.prompt.md.", "y".repeat(1100)),
                "// Generated from prompts/x.md.",
            ]
            .join("\n"),
            "not a header",
        ),
        (
            "# Guide\n\n````md\n```js\n// Prompt: prompts/fake.prompt.md\n```\n// Prompt: prompts/inside.prompt.md\n````\n".to_string(),
            "nested fence",
        ),
    ] {
        assert!(header_prompts(&text).is_empty(), "{why}");
    }
    let entries: Vec<(String, Option<String>)> = header_entries(&format!(
        "// Generated from prompts/a.prompt.md (sha256: {HEX}).\n// Prompt: prompts/b.prompt.md\n# Prompt: prompts/c.prompt.md sha256={HEX}\n// Generated from prompts/a.prompt.md.\n"
    ))
    .iter()
    .map(|e| (e.prompt().to_string(), e.sha256().map(String::from)))
    .collect();
    assert_eq!(
        entries,
        vec![
            ("prompts/a.prompt.md".into(), Some(HEX.into())),
            ("prompts/b.prompt.md".into(), None),
            ("prompts/c.prompt.md".into(), Some(HEX.into())),
        ]
    );
}

#[test]
fn prompt_claims_read_only_the_first_sentence_of_the_opening_paragraph() {
    for (path, text, want) in [
        (
            "prompts/cli/queue.prompt.md",
            "# Queue\n\nOwn `src/queue.mjs` and the entry\n`scripts/run.sh`, and the adapter src/adapter.mjs. It reads `pdd.json`.\n\n## Rules\n\nOwn `src/later.mjs`.\n",
            vec!["scripts/run.sh", "src/adapter.mjs", "src/queue.mjs"],
        ),
        (
            "prompts/cli/x.prompt.md",
            "# X\n\n`src/x.mjs` exports `run(input, ports)` for the [Y rules](y.prompt.md), see [doc](../../docs/x.md#top). More.\n",
            vec!["docs/x.md", "src/x.mjs"],
        ),
        ("prompts/a.prompt.md", "# A\n\n## Purpose\n\nOwn `src/a.mjs`.\n", vec![]),
        (
            "prompts/a.prompt.md",
            "# A\n\nOwn `src/a.mjs` with `x. y` notes and `src/c.mjs`. Own `src/b.mjs`.\n",
            vec!["src/a.mjs", "src/c.mjs"],
        ),
    ] {
        assert_eq!(prompt_claims(path, text), want, "{text}");
    }
}

#[test]
fn header_hash_ignores_approval_metadata_and_json_spacing_but_counts_prose_and_interface() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../test/fixtures/harbor/prompts/place_order.prompt.md");
    let approved = fs::read_to_string(fixture).unwrap();
    let draft = regex::Regex::new(r#"("prose_sha256": )"[a-f0-9]{64}""#)
        .unwrap()
        .replace(
            &approved.replace("\"status\": \"approved\"", "\"status\": \"draft\""),
            "$1\"\"",
        )
        .into_owned();
    assert_ne!(draft, approved);
    let hash = prompt_header_hash(&draft);
    assert_eq!(
        prompt_header_hash(&approved),
        hash,
        "approval metadata does not count"
    );
    let block = regex::Regex::new(r"(?s)```json\n(.*?)\n```")
        .unwrap()
        .captures(&approved)
        .unwrap()[1]
        .to_string();
    let compact = serde_json::to_string(&serde_json::from_str::<Value>(&block).unwrap()).unwrap();
    assert_eq!(
        prompt_header_hash(&approved.replace(&block, &compact)),
        hash,
        "JSON spacing does not count"
    );
    for (from, to) in [
        ("in whole cents.", "in cents."),
        ("\"maximum\": 20", "\"maximum\": 30"),
        (
            "\"status\": \"approved\",",
            "\"status\": \"approved\", \"kind\": \"partial\",",
        ),
    ] {
        assert_ne!(
            prompt_header_hash(&approved.replace(from, to)),
            hash,
            "{from}"
        );
    }
    let plain = "# No interface\n\nOwn `src/x.mjs`.\n";
    let sha = |t: &str| sha256_hex(t.as_bytes());
    assert_eq!(prompt_header_hash(plain), sha(plain));

    let state = |h: Option<&str>, p: Option<&str>| {
        let s = header_hash_state(h, p.map(str::as_bytes));
        (
            s.expected().map(String::from),
            s.state().to_string(),
            s.legacy(),
        )
    };
    let some = |s: &str| Some(s.to_string());
    assert_eq!(
        state(Some(&hash), Some(&approved)),
        (some(&hash), "current".into(), false)
    );
    assert_eq!(
        state(Some(&sha(&approved)), Some(&approved)),
        (some(&hash), "current".into(), true)
    );
    assert_eq!(
        state(Some(&sha(&draft)), Some(&approved)),
        (some(&hash), "stale".into(), false)
    );
    assert_eq!(
        state(None, Some(&approved)),
        (some(&hash), "none".into(), false)
    );
    assert_eq!(state(Some(&hash), None), (None, "unknown".into(), false));
}

#[test]
fn module_hash_ignores_the_header_and_update_header_hash_refreshes_it_in_place() {
    let base = prompt_header_hash("# Widget\n\nOwn `src/a.mjs`.\n");
    let bare = "// Generated from prompts/widget.prompt.md.\nexport const x = 1;\n";
    for same in [
        format!("// Generated from prompts/widget.prompt.md (sha256: {HEX}).\nexport const x = 1;\n"),
        format!("\u{FEFF}// Generated from prompts/widget.prompt.md (sha256: {base}).\r\nexport const x = 1;\r\n"),
    ] {
        assert_eq!(module_content_hash(bare), module_content_hash(&same));
    }
    assert_ne!(
        module_content_hash(bare),
        module_content_hash(&bare.replace('1', "2"))
    );

    let (updated, changed) = update_header_hash(bare, "prompts/widget.prompt.md", &base);
    assert!(changed);
    assert_eq!(
        updated,
        format!(
            "// Generated from prompts/widget.prompt.md (sha256: {base}).\nexport const x = 1;\n"
        )
    );
    assert!(!update_header_hash(&updated, "prompts/widget.prompt.md", &base).1);
    let eq_style = format!("# Prompt: prompts/widget.prompt.md sha256={HEX}\nx = 1\n");
    assert_eq!(
        update_header_hash(&eq_style, "prompts/widget.prompt.md", &base).0,
        format!("# Prompt: prompts/widget.prompt.md sha256={base}\nx = 1\n")
    );
    let headerless = "export const y = 2;\n";
    assert_eq!(
        update_header_hash(headerless, "prompts/widget.prompt.md", &base),
        (headerless.to_string(), false)
    );
    let spaces = format!(
        "{}!\n// Generated from prompts/widget.prompt.md{}!\n",
        " ".repeat(1050),
        " ".repeat(1000)
    );
    assert!(header_entries(&spaces).is_empty());
    assert!(!update_header_hash(&spaces, "prompts/widget.prompt.md", &base).1);
}

#[test]
fn reminder_text_matches_the_module_status() {
    // reminder_for_module is the single source of the reminder words; check it through a real map.
    let repo = Repo::new(&[
        ("prompts/a.prompt.md", "# A\n\nOwn `src/a.mjs`.\n"),
        (
            "src/a.mjs",
            "// Prompt: prompts/a.prompt.md\nexport const a = 1;\n",
        ),
    ]);
    repo.write(
        "src/a.mjs",
        "// Prompt: prompts/a.prompt.md\nexport const a = 2;\n",
    );
    let result = pdd_core::ownership::changed_map::analyze_changed_map(
        pdd_core::ownership::changed_map::ChangedMapRequest {
            cwd: &repo.root(),
            files: &[],
            from: None,
            all: false,
            branch: false,
        },
    );
    let row = &result.report().unwrap().modules()[0];
    assert_eq!(
        reminder_for_module(row).as_deref(),
        Some("Verify prompts/a.prompt.md still matches src/a.mjs (OK for pure bugfixes or split prompt/code PRs).")
    );
}

// ---- scenario/discovery CLI tests (merged from the core-scen fork) ----
// Ports: test/crlf-story-criteria.test.mjs (CLI E2E), test/scenario-compile-patch-null.test.mjs (CLI),
// test/polyglot-orphan-test-json.test.mjs (Go CLI E2E), test/tests-found-by-name.test.mjs (offline selection).

fn scen_put(root: &Path, rel: &str, text: &str) {
    let path = root.join(rel);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn scen_git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "t")
        .env("GIT_AUTHOR_EMAIL", "t@example.com")
        .env("GIT_COMMITTER_NAME", "t")
        .env("GIT_COMMITTER_EMAIL", "t@example.com")
        .output()
        .expect("git");
    assert!(
        out.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// A committed Git repo in `<tmp>/repo` with a separate `<tmp>/home`.
fn scen_repo(files: &[(&str, String)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let repo = dir.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    fs::create_dir_all(dir.path().join("home")).unwrap();
    for (rel, text) in files {
        scen_put(&repo, rel, text);
    }
    scen_git(&repo, &["init", "-q", "-b", "main"]);
    scen_git(&repo, &["add", "-A"]);
    scen_git(&repo, &["commit", "-qm", "init"]);
    dir
}

/// Runs the real binary offline: temp HOME/state, runtime URL on a closed loopback port.
fn scen_pdd(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(dir.join("repo"))
        .env("HOME", dir.join("home"))
        .env("PDD_STATE_DIR", dir.join("home/state"))
        .env("PDD_RUNTIME_URL", "http://127.0.0.1:9")
        .envs(mock_lint::HOSTED_TEST_ENV)
        .env("PDD_NO_SKILL_SYNC", "1")
        .output()
        .expect("run pdd");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn scen_json(dir: &Path, args: &[&str]) -> Value {
    let (code, out, err) = scen_pdd(dir, args);
    assert_eq!(code, 0, "pdd {args:?}: {out}\n{err}");
    serde_json::from_str(&out).unwrap_or_else(|e| panic!("pdd {args:?} JSON: {e}\n{out}"))
}

const SCEN_FLOW_STORY: &str = "# Greeter flow\n\n## Flow\n\n1. User opens terminal\n2. User runs greeter\n\n## Acceptance criteria  \t\n\n1. Prints hello on stdout\n   with trailing newline.\n2. Exits with code 0.\n\n## Notes\n\n1. Unrelated numbered note.\n";

fn scen_greet_test(checks: Value) -> String {
    serde_json::to_string_pretty(&json!({
        "story_path": "user_stories/g.md",
        "entry_path": "prompts/g.prompt.md",
        "steps": [{"id": "s1", "op": "cli", "input": {"argv": []}, "checks": checks}]
    }))
    .unwrap()
        + "\n"
}

#[test]
fn scen_crlf_stories_read_the_same_as_lf_in_status_lint_and_affected_tests() {
    let dir = scen_repo(&[
        (
            "prompts/g.prompt.md",
            "# G\n\nOwn `bin/g.py`.\n\n## Dependencies\n\nNone.\n".to_string(),
        ),
        (
            "tests/g.json",
            scen_greet_test(
                json!({"1": ["result", "/stdout", "=", "hello\n"], "2": ["result", "/exit_code", "=", 0]}),
            ),
        ),
        ("user_stories/g.md", SCEN_FLOW_STORY.to_string()),
    ]);
    let d = dir.path();
    let lf_status = scen_json(d, &["status", "--json"]);
    assert_eq!(lf_status["counts"]["stories"], 1);
    let lf_files = scen_json(d, &["status", "--files", "--json"]);
    assert_eq!(lf_files["stories"].as_array().map(Vec::len), Some(1));

    fs::write(
        d.join("repo/user_stories/g.md"),
        SCEN_FLOW_STORY.replace('\n', "\r\n"),
    )
    .unwrap();
    let crlf_status = scen_json(d, &["status", "--json"]);
    assert_eq!(
        crlf_status["counts"]["stories"],
        lf_status["counts"]["stories"]
    );
    assert_eq!(crlf_status["counts"]["tests"], lf_status["counts"]["tests"]);
    assert_eq!(crlf_status["counts"]["orphans"], 0);
    let crlf_files = scen_json(d, &["status", "--files", "--json"]);
    assert_eq!(crlf_files["stories"], lf_files["stories"]);
    let lint = scen_json(d, &["lint", "--json"]);
    assert_eq!(lint["ok"], true, "{lint}");
    assert_eq!(lint["problems"], json!([]));

    // `pdd test --affected --files --json` selects a Story whose only edit is CRLF.
    let simple = "# Simple\n\n## Acceptance criteria\n\n1. Prints hello on stdout.\n";
    fs::write(d.join("repo/user_stories/g.md"), simple).unwrap();
    fs::write(
        d.join("repo/tests/g.json"),
        scen_greet_test(json!({"1": ["result", "/stdout", "=", "hello\n"]})),
    )
    .unwrap();
    scen_git(&d.join("repo"), &["add", "-A"]);
    scen_git(&d.join("repo"), &["commit", "-qm", "simple"]);
    fs::write(
        d.join("repo/user_stories/g.md"),
        simple.replace('\n', "\r\n"),
    )
    .unwrap();
    let affected = scen_json(d, &["test", "--affected", "--files", "--json"]);
    assert_eq!(affected["affected_stories"], json!(["user_stories/g.md"]));
}

#[test]
fn scen_lint_reports_patch_null_warnings_in_text_and_json_and_none_for_set() {
    let story = "# Employee self-service grant read\n\nAs an employee, I want to read my own grant without delegation fields set.\n\n## Acceptance criteria\n\n1. Reading an employee grant returns the grant record when delegation fields are null.\n";
    let actor =
        json!({"actor": {"user_id": "emp-1", "delegation_id": "del-1", "delegator_id": "mgr-1"}});
    let check = json!({"1": [["result", "/ok", "=", true]]});
    let p21 = json!({
        "schema_version": "pdd.scenario.short.v1", "entry_path": "prompts/grant.prompt.md",
        "seeds": {"base_world": {"session": {"token": "abc"}}, "base_input": actor},
        "initial_world": {"$use": "base_world", "patch": {"session": {"token": null}}},
        "steps": [{"id": "finance-reads-grant", "op": "read_grant", "from": "base_input",
                   "patch": {"actor": {"delegation_id": null, "delegator_id": null}}, "checks": check}]
    });
    let p22 = json!({
        "schema_version": "pdd.scenario.short.v1", "entry_path": "prompts/grant.prompt.md",
        "seeds": {"base_input": actor},
        "steps": [{"id": "employee-reads-grant", "op": "read_grant", "from": "base_input",
                   "set": {"/actor/delegation_id": null, "/actor/delegator_id": null}, "checks": check}]
    });
    let dir = scen_repo(&[
        (
            "prompts/grant.prompt.md",
            "# Employee grant service\n\nExpose `read_grant({ actor })` returning `{ ok: boolean }`.\n\n## Domain decisions\n\nAccept an `actor` object with `user_id` and nullable `delegation_id` and `delegator_id` fields.\n".to_string(),
        ),
        ("user_stories/P21-employee-self-service.md", story.to_string()),
        ("tests/P21-employee-self-service.json", serde_json::to_string_pretty(&p21).unwrap()),
        ("user_stories/P22-clean-set.md", story.to_string()),
        ("tests/P22-clean-set.json", serde_json::to_string_pretty(&p22).unwrap()),
    ]);
    let d = dir.path();
    let (code, out, err) = scen_pdd(d, &["lint"]);
    assert_eq!(code, 0, "{out}\n{err}");
    let text = format!("{out}{err}");
    assert!(text.contains("[patch-null-deletes-key]"), "{text}");
    for field in [
        "step \"finance-reads-grant\": \"patch\" sets \"actor.delegation_id\" to null",
        "initial_world: \"patch\" sets \"session.token\" to null",
    ] {
        assert!(text.contains(field), "{field}\n{text}");
    }
    assert!(
        text.contains("Use \"set\": { \"/actor/delegation_id\": null }"),
        "{text}"
    );
    assert!(!text.contains("P22-clean-set"), "{text}");

    let rfc = |v: &Value| {
        v["warnings"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|w| w.as_str().unwrap_or("").contains("RFC 7396"))
            .count()
    };
    assert_eq!(rfc(&scen_json(d, &["lint", "--json"])), 3);
    assert_eq!(rfc(&scen_json(d, &["lint", "--json", "P22-clean-set"])), 0);
}

#[test]
fn scen_polyglot_repo_with_json_test_vectors_reports_no_orphans() {
    let mut files: Vec<(String, String)> = vec![
        (
            "go.mod".into(),
            "module example.com/toml\n\ngo 1.22\n".into(),
        ),
        ("decode.go".into(), "package toml\n".into()),
        (
            "internal/toml-test/tests/invalid/bad.json".into(),
            "[\"not\", \"a\", \"scenario\"]\n".into(),
        ),
    ];
    for i in 0..15 {
        files.push((
            format!("internal/toml-test/tests/valid/array/case-{i}.json"),
            json!({"a": [{"type": "bool", "value": if i % 2 == 0 { "true" } else { "false" }}]})
                .to_string(),
        ));
    }
    let refs: Vec<(&str, String)> = files.iter().map(|(p, t)| (p.as_str(), t.clone())).collect();
    let dir = scen_repo(&refs);
    let d = dir.path();
    let status = scen_json(d, &["status", "--json"]);
    assert_eq!(status["counts"]["stories"], 0);
    assert_eq!(status["counts"]["orphans"], 0);
    assert_eq!(status["orphans"], json!([]));
    assert_eq!(
        scen_json(d, &["status", "--files", "--json"])["orphans"],
        json!([])
    );
    let lint = scen_json(d, &["lint", "--json"]);
    assert_eq!(lint["ok"], true, "{lint}");
    assert_eq!(lint["problems"], json!([]));
}

#[test]
fn scen_test_selection_offline_names_missing_tests_and_unknown_stories() {
    let harbor = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../test/fixtures/harbor");
    let story = fs::read_to_string(harbor.join("user_stories/place-order.md")).unwrap();
    let test = fs::read_to_string(harbor.join("tests/place-order.json")).unwrap();
    let prompt = fs::read_to_string(harbor.join("prompts/place_order.prompt.md")).unwrap();
    let dir = scen_repo(&[
        ("prompts/place_order.prompt.md", prompt),
        (
            "user_stories/phone/p17.md",
            story.replace("# Place a coffee order", "# P17"),
        ),
        ("user_stories/place-order.md", story),
        ("tests/place-order.json", test),
    ]);
    let d = dir.path();
    let line = "user_stories/phone/p17.md has no test: expected tests/p17.json (or p17.json in any test or tests folder).";
    for word in ["p17", "user_stories/phone/p17.md"] {
        let (code, out, err) = scen_pdd(d, &["test", word]);
        assert_eq!(code, 2, "{word}: {out}\n{err}");
        assert!(err.contains(line), "{word}: {err}");
    }
    let (code, out, err) = scen_pdd(d, &["test", "nope"]);
    assert_eq!(code, 2, "{out}\n{err}");
    // Rust names the unknown word only; the JS CLI also listed every Story (recorded as a gap).
    assert!(err.contains("nope"), "{err}");
    let (code, out, err) = scen_pdd(d, &["test", "--files", "place-order"]);
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(out.contains("tests/place-order.json"), "{out}");
}

#[test]
fn scen_story_lint_matches_for_lf_crlf_and_cr_stories() {
    use pdd_lint::story::lint_story;
    let lf = SCEN_FLOW_STORY;
    let lint = |text: &str| {
        serde_json::to_value(lint_story(text, "user_stories/greet.md", false)).unwrap()
    };
    for variant in [lf.replace('\n', "\r\n"), lf.replace('\n', "\r")] {
        assert_eq!(lint(&variant), lint(lf), "{variant:?}");
    }
}

#[test]
fn scen_test_refuses_duplicate_and_invalid_tests_locally_by_file() {
    let harbor = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../test/fixtures/harbor");
    let story = fs::read_to_string(harbor.join("user_stories/place-order.md")).unwrap();
    let test = fs::read_to_string(harbor.join("tests/place-order.json")).unwrap();
    let with_story = |sp: &str| test.replace("user_stories/place-order.md", sp);
    let dir = scen_repo(&[
        (
            "prompts/place_order.prompt.md",
            fs::read_to_string(harbor.join("prompts/place_order.prompt.md")).unwrap(),
        ),
        (
            "user_stories/phone/p17.md",
            story.replace("# Place a coffee order", "# P17"),
        ),
        ("tests/p17.json", with_story("user_stories/phone/p17.md")),
        (
            "test/runtime/p17.json",
            with_story("user_stories/phone/p17.md"),
        ),
        (
            "user_stories/other.md",
            story.replace("# Place a coffee order", "# Other"),
        ),
        (
            "tests/other.json",
            "{\"schema_version\": \"prompt-runtime.program-scenario.v1\",".to_string(),
        ),
    ]);
    // Rust refuses before any upload with exit 4 and names the file on stderr. (The JS CLI also
    // printed a --json row per refused test and still ran the other Stories; recorded as a gap.)
    let dup = "user_stories/phone/p17.md has 2 files named p17.json: test/runtime/p17.json and tests/p17.json. Keep one.";
    for (word, words) in [
        ("p17", vec!["test/runtime/p17.json", dup]),
        ("tests/p17.json", vec![dup]),
        ("other", vec!["tests/other.json", "not valid JSON"]),
    ] {
        let (code, out, err) = scen_pdd(dir.path(), &["test", word, "--json"]);
        assert_eq!(code, 4, "{word}: {out}\n{err}");
        for text in words {
            assert!(
                err.contains(text) || out.contains(text),
                "{word}: {text}\nout={out}\nerr={err}"
            );
        }
    }
}

// ---- `pdd prove` / `pdd product` through the real binary (ported from test/core/prove.test.mjs,
// ---- test/core/formal-verify.test.mjs and test/redteam-hardening.test.mjs).

fn prove_git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "Test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .output()
        .expect("git");
    assert!(
        out.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn prove_put(root: &Path, rel: &str, content: &str) {
    let p = root.join(rel);
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, content).unwrap();
}

fn prove_repo(files: &[(&str, &str)]) -> (tempfile::TempDir, PathBuf) {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    prove_git(&root, &["init", "-q", "-b", "main"]);
    for (rel, content) in files {
        prove_put(&root, rel, content);
    }
    prove_git(&root, &["add", "-A"]);
    prove_git(&root, &["commit", "-q", "-m", "base"]);
    (tmp, root)
}

fn prove_pdd(cwd: &Path, args: &[&str], env: &[(&str, &str)]) -> (i32, String, String) {
    let home = tempfile::tempdir().unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
    cmd.args(args)
        .current_dir(cwd)
        .env("HOME", home.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_NO_SKILL_SYNC", "1")
        .env_remove("PDD_CAPABILITIES");
    for (k, v) in env {
        cmd.env(k, v);
    }
    let out = cmd.output().unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn prove_cli_human_output_shows_inline_tiers_and_shadow_bin_guidance() {
    let (_t, root) = prove_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","paths":[{"id":"cli-smoke","tier":"real-host","when":["src/**"],"run":"true"}]}}"#,
        ),
        ("src/app.sh", "echo hi\n"),
    ]);
    prove_git(&root, &["checkout", "-q", "-b", "feat"]);
    prove_put(&root, "src/app.sh", "echo hello\n");
    prove_git(&root, &["commit", "-q", "-am", "greet"]);
    let (code, out, err) = prove_pdd(&root, &["prove"], &[]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.lines().any(|l| l == "Proved."), "{out}");
    assert!(out.contains("cli-smoke [real-host]"), "{out}");
    assert!(
        out.contains(
            "Proof tiers: simulated=Proved, real-host run=Proved, adversarial run=Not proved"
        ),
        "proof tiers must be visible without --verbose:\n{out}"
    );
    let (code, out, err) = prove_pdd(&root, &["prove", "--verbose"], &[]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("cli-smoke [real-host]"), "{out}");
    assert!(
        out.contains(
            "Proof tiers: simulated=Proved, real-host run=Proved, adversarial run=Not proved"
        ),
        "proof tiers must also be visible with --verbose:\n{out}"
    );

    // A failing adversarial check shows its tag and fails the run.
    let (_t, adv) = prove_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","paths":[{"id":"break-it","scope":"adversarial","when":["src/**"],"run":"exit 1"}]}}"#,
        ),
        ("src/app.sh", "echo 1\n"),
    ]);
    prove_git(&adv, &["checkout", "-q", "-b", "feat"]);
    prove_put(&adv, "src/app.sh", "echo 2\n");
    let (code, out, err) = prove_pdd(&adv, &["prove", "--verbose"], &[]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(err.contains("break-it [adversarial]"), "{out}{err}");
    assert!(
        err.contains(
            "Proof tiers: simulated=Proved, real-host run=Not proved, adversarial run=Failed"
        ),
        "failing adversarial run must still display proof tiers:\n{err}"
    );

    // An untracked, unignored .venv/bin/pytest blocks the run before any test executes.
    let (_t, py) = prove_repo(&[
        ("pyproject.toml", "[project]\nname = \"demo\"\n"),
        ("tests/test_ok.py", "def test_ok():\n    assert 1 == 1\n"),
    ]);
    test_executable::write_executable(
        &py.join(".venv/bin/pytest"),
        format!("#!/bin/sh\necho RAN > {}/ran.txt\nexit 0\n", py.display()),
        0o755,
    );
    let (code, out, _) = prove_pdd(&py, &["prove", "--json"], &[]);
    assert_eq!(code, 1, "{out}");
    let receipt: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(
        (&receipt["outcome"], &receipt["test"]),
        (&json!("Failed"), &Value::Null)
    );
    let (code, _, err) = prove_pdd(&py, &["prove"], &[]);
    assert_eq!(code, 1);
    assert!(
        err.contains("[diff-shadow-bin]") && err.contains("under .venv/bin/"),
        "{err}"
    );
    assert!(
        err.contains("Add \".venv/\" to .gitignore") && !err.contains("node_modules/.bin"),
        "{err}"
    );
    assert!(!py.join("ran.txt").exists());
}

// prove.test.mjs live-repo polish #7: a failing `git status` never certifies a clean checkout.
#[test]
fn prove_cli_failed_git_status_reports_unknown_scope() {
    let (_t, root) = prove_repo(&[("pdd.json", r#"{"verify":{"test":"true"}}"#)]);
    let real_git = String::from_utf8(
        Command::new("sh")
            .args(["-c", "command -v git"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap()
    .trim()
    .to_string();
    let fake = tempfile::tempdir().unwrap();
    test_executable::write_executable(
        &fake.path().join("git"),
        format!("#!/bin/sh\nif [ \"$1\" = -c ] && [ \"$3\" = -c ]; then is_status=$5; else is_status=$1; fi\nif [ \"$is_status\" = status ]; then echo 'fatal: index corrupt' >&2; exit 128; fi\nexec {real_git} \"$@\"\n"),
        0o755,
    );
    let path = format!(
        "{}:{}",
        fake.path().display(),
        std::env::var("PATH").unwrap_or_default()
    );
    // Rust reports the unknown scope; unlike JS it still exits 0 and says dirty=false (Rust gap).
    let (_code, out, err) = prove_pdd(
        &root,
        &["prove", "--base", "main", "--json"],
        &[("PATH", &path)],
    );
    let receipt: Value = serde_json::from_str(&out).unwrap_or_else(|_| panic!("{out}{err}"));
    assert_eq!(receipt["proofScope"], json!("unknown"), "{out}");
}

// Untiered checks default to simulated and --require-clean refuses dirty worktrees.
#[test]
fn prove_cli_3958_dirty_warning_require_clean_tier_and_focused_tests() {
    let (_tmp, root) = prove_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","paths":[{"id":"cli-smoke","when":["src/**"],"run":"echo ok","needs":[]}]}}"#,
        ),
        ("src/outbound.py", "x = 1\n"),
        ("tests/test_outbound.py", "def test_ok(): pass\n"),
    ]);
    prove_git(&root, &["checkout", "-q", "-b", "feat"]);
    prove_put(&root, "src/outbound.py", "x = 2\n");

    // 1. Dirty proof WITHOUT --require-clean in human mode exits 0 with prominent warning on stdout & stderr.
    let (code, out, err) = prove_pdd(&root, &["prove", "--base", "main", "--focused"], &[]);
    assert_eq!(code, 0, "out={out}\nerr={err}");
    assert!(out.lines().any(|l| l == "Proved."), "{out}");
    assert!(
        out.contains("Warning:") && out.contains("proofScope: \"working-tree\""),
        "expected prominent dirty warning in human summary:\n{out}"
    );
    assert!(
        err.contains("Warning:") && err.contains("proofScope: \"working-tree\""),
        "expected prominent dirty warning on stderr:\n{err}"
    );

    // 2. Dirty proof WITHOUT --require-clean in JSON mode keeps stdout valid JSON, warns on stderr,
    //    and reports untiered recipe as tier="simulated" with realHost="Not proved".
    let (code, out, err) = prove_pdd(
        &root,
        &["prove", "--base", "main", "--focused", "--json"],
        &[],
    );
    assert_eq!(code, 0, "out={out}\nerr={err}");
    let rec: Value = serde_json::from_str(&out).unwrap_or_else(|e| panic!("{e}: {out}"));
    assert_eq!(rec["dirty"], json!(true));
    assert_eq!(rec["proofScope"], json!("working-tree"));
    assert_eq!(rec["checks"][0]["tier"], json!("simulated"));
    assert_eq!(rec["proofTiers"]["simulated"]["status"], json!("Proved"));
    assert_eq!(rec["proofTiers"]["realHost"]["status"], json!("Not proved"));
    assert!(
        err.contains("Warning:") && err.contains("proofScope: \"working-tree\""),
        "expected dirty warning on stderr in JSON mode:\n{err}"
    );

    // 3. Dirty proof WITH --require-clean fails closed (exit 3) listing the dirty file.
    let (code, out, err) = prove_pdd(
        &root,
        &["prove", "--base", "main", "--focused", "--require-clean"],
        &[],
    );
    assert_eq!(code, 3, "out={out}\nerr={err}");
    assert!(
        out.contains("[dirty-worktree]") && out.contains("src/outbound.py"),
        "expected dirty-worktree diagnostic:\n{out}"
    );

    // 4. Modify tests/test_outbound.py and commit: clean worktree passes --require-clean
    //    both with bare --focused and with explicit --focused <cmd>.
    prove_put(
        &root,
        "tests/test_outbound.py",
        "def test_ok(): assert 1 == 1\n",
    );
    prove_git(&root, &["add", "-A"]);
    prove_git(&root, &["commit", "-q", "-m", "commit outbound and test"]);

    // 4a. Explicit merge-base trust refuses custom `--focused CMD` overrides.
    let (code, out, err) = prove_pdd(
        &root,
        &[
            "prove",
            "--base",
            "main",
            "--trust-base",
            "--focused",
            "echo focused-ok",
            "--require-clean",
            "--json",
        ],
        &[],
    );
    assert_eq!(code, 3, "out={out}\nerr={err}");
    let refused: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(refused["trustMode"], json!("base"));
    assert_eq!(refused["trustBase"], json!(true));
    assert_eq!(refused["trustWorktree"], json!(false));
    assert!(
        out.contains("[trust-base-focused-command]"),
        "expected trust-base-focused-command diagnostic:\n{out}"
    );

    // 4b. Explicit working-tree trust permits an explicit `--focused CMD`.
    let (code, out, err) = prove_pdd(
        &root,
        &[
            "prove",
            "--base",
            "main",
            "--trust-worktree",
            "--focused",
            "echo focused-ok",
            "--require-clean",
            "--json",
        ],
        &[],
    );
    assert_eq!(code, 0, "out={out}\nerr={err}");
    let rec: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(rec["schema_version"], json!("pdd.prove.v2"));
    assert_eq!(rec["trustMode"], json!("worktree"));
    assert_eq!(rec["trustBase"], json!(false));
    assert_eq!(rec["dirty"], json!(false));
    assert_eq!(rec["test"]["focused"], json!(true));
    assert_eq!(rec["test"]["command"], json!("echo focused-ok"));
    assert_eq!(rec["test"]["ok"], json!(true));

    // 5. Full prove (no --focused) on clean committed tree with --require-clean exits 0 with NO dirty warning.
    let (code, out, err) = prove_pdd(&root, &["prove", "--base", "main", "--require-clean"], &[]);
    assert_eq!(code, 0, "out={out}\nerr={err}");
    assert!(out.lines().any(|l| l == "Proved."), "{out}");
    assert!(
        !out.contains("dirty working tree") && !err.contains("dirty working tree"),
        "clean proof must not warn:\nout={out}\nerr={err}"
    );

    // 6. `pdd prove --help` documents `--require-clean` and keeps lines <= 79 columns.
    let (code, help_out, help_err) = prove_pdd(&root, &["prove", "--help"], &[]);
    assert_eq!(code, 0, "{help_out}{help_err}");
    assert!(help_out.contains("--require-clean"), "{help_out}");
    assert!(help_out.contains("--isolated"), "{help_out}");
    assert!(help_out.contains("pdd prove contrast"), "{help_out}");
    for line in help_out.lines() {
        assert!(
            line.chars().count() <= 79,
            "pdd prove --help line exceeds 79 chars ({}): {line:?}",
            line.chars().count()
        );
    }
}

#[test]
fn prove_cli_routes_contrast_and_legacy_alias_and_rejects_mixed_flags() {
    let (_tmp, root) = prove_repo(&[("src/app.sh", "echo ERR_EMPTY\nexit 1\n")]);
    prove_git(&root, &["checkout", "-q", "-b", "feat"]);
    prove_put(&root, "src/app.sh", "echo ready\n");
    prove_git(&root, &["commit", "-q", "-am", "fix the defect"]);

    let (code, out, err) = prove_pdd(&root, &["prove", "contrast", "--help"], &[]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.starts_with("Usage: pdd prove contrast"), "{out}");
    assert!(!out.contains("--focused"), "{out}");

    for prefix in [&["prove", "contrast"][..], &["prove"][..]] {
        let mut args = prefix.to_vec();
        args.extend([
            "--base",
            "main",
            "--test",
            "sh src/app.sh",
            "--expect",
            "ERR_EMPTY",
            "--json",
        ]);
        let (code, out, err) = prove_pdd(&root, &args, &[]);
        assert_eq!(code, 0, "{args:?}: {out}{err}");
        let receipt: Value = serde_json::from_str(&out).unwrap();
        assert_eq!(receipt["mode"], json!("bug-contrast"));
        assert_eq!(receipt["outcome"], json!("Proved"));

        for flag in [
            "--focused",
            "--trust-base",
            "--trust-worktree",
            "--isolated",
            "--verbose",
        ] {
            args.push(flag);
            let (code, out, err) = prove_pdd(&root, &args, &[]);
            assert_eq!(code, 2, "{args:?}: {out}{err}");
            args.pop();
        }
    }

    let (code, out, err) = prove_pdd(&root, &["prove", "contrast"], &[]);
    assert_eq!(code, 2, "{out}{err}");
}

#[cfg(unix)]
mod prove_overhaul {
    use serde_json::Value;
    use std::fs;
    use std::path::Path;
    use std::process::{Command, Output};
    use tempfile::TempDir;

    fn git(root: &Path, args: &[&str]) -> Output {
        let output = Command::new("git")
            .args(args)
            .current_dir(root)
            .env("GIT_AUTHOR_NAME", "Test")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "Test")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        output
    }

    fn setup(files: &[(&str, &str)]) -> TempDir {
        let workspace = tempfile::tempdir().unwrap();
        git(workspace.path(), &["init", "-q", "-b", "main"]);
        for (path, body) in files {
            let path = workspace.path().join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, body).unwrap();
        }
        git(workspace.path(), &["add", "."]);
        git(workspace.path(), &["commit", "-qm", "base"]);
        workspace
    }

    fn prove(root: &Path, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(["prove", "--base", "main", "--json"])
            .args(args)
            .current_dir(root)
            .output()
            .unwrap()
    }

    fn receipt(output: &Output, code: i32) -> Value {
        assert_eq!(output.status.code(), Some(code), "{output:?}");
        serde_json::from_slice(&output.stdout).unwrap()
    }

    #[test]
    fn prompt_only_proof_reminds_about_the_runbook() {
        let workspace = setup(&[
            ("prompts/coffee.prompt.md", "# Coffee\n"),
            (".pdd/live-test.md", "touch should-never-run\n"),
        ]);
        let root = workspace.path();
        fs::write(root.join("prompts/coffee.prompt.md"), "# Coffee orders\n").unwrap();
        let output = prove(root, &[]);
        let result = receipt(&output, 0);
        assert_eq!(result["summary"], "Lint clean · no code files changed");
        assert_eq!(result["liveTestRunbook"], ".pdd/live-test.md");
        assert!(String::from_utf8_lossy(&output.stderr)
            .contains("Live-test runbook: .pdd/live-test.md"));
        assert!(result["test"].is_null());
        assert!(!root.join("should-never-run").exists());
    }

    #[test]
    fn isolated_proof_runs_the_working_tree_and_leaves_no_output_in_the_caller() {
        let workspace = setup(&[
            (
                "pdd.json",
                r#"{"verify":{"timeout_minutes":25,"test":"grep working src.txt && touch build-output","formal_command":"echo formal"}}"#,
            ),
            ("src.txt", "committed\n"),
        ]);
        let root = workspace.path();
        fs::write(root.join("src.txt"), "working\n").unwrap();
        let output = prove(root, &["--isolated"]);
        let result = receipt(&output, 0);
        assert_eq!(result["timeoutMinutes"], 25);
        assert_eq!(
            result["test"]["command"],
            "grep working src.txt && touch build-output"
        );
        assert_eq!(result["formal"]["summary"], "formal");
        assert!(String::from_utf8_lossy(&output.stderr)
            .contains("Move verify.formal_command into verify.checks[]"));
        assert!(!root.join("build-output").exists());
        let worktrees = git(root, &["worktree", "list", "--porcelain"]);
        assert_eq!(
            String::from_utf8_lossy(&worktrees.stdout)
                .matches("worktree ")
                .count(),
            1
        );
        assert_eq!(
            receipt(&prove(root, &["--isolated", "--timeout", "1"]), 0)["timeoutMinutes"],
            1
        );
    }

    #[test]
    fn strict_auto_detection_withholds_a_changed_runner_manifest() {
        let workspace = setup(&[("package.json", r#"{"scripts":{"test":"exit 0"}}"#)]);
        let root = workspace.path();
        fs::write(
            root.join("package.json"),
            r#"{"scripts":{"test":"touch was-run"}}"#,
        )
        .unwrap();
        let output = prove(root, &["--trust-base"]);
        let result = receipt(&output, 3);
        assert!(result["notProvedReasons"][0]
            .as_str()
            .unwrap()
            .contains("trust-base-test-discovery"));
        assert!(result["test"].is_null());
        assert!(!root.join("was-run").exists());
    }

    #[test]
    fn prompt_only_changes_still_run_an_explicit_test_selected_by_path() {
        let workspace = setup(&[
            (
                "pdd.json",
                r#"{"verify":{"test":"exit 7","test_paths":["docs/**"]}}"#,
            ),
            ("docs/guide.md", "# Before\n"),
        ]);
        fs::write(workspace.path().join("docs/guide.md"), "# After\n").unwrap();
        let result = receipt(&prove(workspace.path(), &[]), 1);
        assert_eq!(result["test"]["exitCode"], 7);
        assert!(result.get("summary").is_none());
    }

    #[test]
    fn untracked_fixture_replacing_a_deleted_scenario_requires_code_proof() {
        let workspace = setup(&[(
            "tests/demo.json",
            r#"{"entry_path":"prompts/demo.prompt.md","steps":[]}"#,
        )]);
        let root = workspace.path();
        git(root, &["rm", "--cached", "tests/demo.json"]);
        fs::write(root.join("tests/demo.json"), r#"{"fixture":true}"#).unwrap();
        let result = receipt(&prove(root, &["--include-untracked"]), 3);
        assert!(result.get("summary").is_none());
        assert!(result["notProvedReasons"][0]
            .as_str()
            .unwrap()
            .contains("no standard test runner detected"));
    }
    #[test]
    fn proof_signals_unregister_worktrees_and_discard_temporary_files() {
        use std::process::Stdio;
        use std::time::{Duration, Instant};
        for (signal, contrast) in [("-INT", false), ("-TERM", true)] {
            let repo = setup(&[
                ("app.py", "before"),
                (
                    "pdd.json",
                    r#"{"verify":{"test":"pwd; touch \"$TMPDIR/started\"; sleep 30"}}"#,
                ),
            ]);
            let root = repo.path();
            fs::write(root.join("app.py"), "after").unwrap();
            let tmp = tempfile::tempdir().unwrap();
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
            cmd.current_dir(root).env("TMPDIR", tmp.path()).arg("prove");
            if contrast {
                cmd.args([
                    "contrast",
                    "--test",
                    r#"touch "$TMPDIR/started"; sleep 30"#,
                    "--expect",
                    "bug",
                ]);
            } else {
                cmd.arg("--isolated");
            }
            let mut child = cmd
                .args(["--base", "main", "--json"])
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            let start = Instant::now();
            while !tmp.path().join("started").exists()
                && start.elapsed() < Duration::from_secs(8)
                && child.try_wait().unwrap().is_none()
            {
                std::thread::sleep(Duration::from_millis(25));
            }
            assert!(Command::new("kill")
                .args([signal, &child.id().to_string()])
                .status()
                .unwrap()
                .success());
            let output = child.wait_with_output().unwrap();
            assert!(tmp.path().join("started").exists(), "{output:?}");
            receipt(&output, 3);
            assert_eq!(
                String::from_utf8_lossy(&git(root, &["worktree", "list", "--porcelain"]).stdout)
                    .matches("worktree ")
                    .count(),
                1
            );
            assert!(fs::read_dir(tmp.path()).unwrap().all(|p| !p
                .unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with("pdd-prove-")));
        }
    }

    #[test]
    fn contention_waits_for_the_lock_and_reports_elapsed_time() {
        let repo = setup(&[("pdd.json", r#"{"verify":{"test":"true"}}"#)]);
        let root = repo.path();
        let lock = fs::File::create(root.join(".git/pdd-prove.lock")).unwrap();
        lock.lock().unwrap();
        fs::write(
            root.join(".git/pdd-prove.lock.holder"),
            std::process::id().to_string(),
        )
        .unwrap();
        std::thread::scope(|scope| {
            let waiter = scope.spawn(|| prove(root, &[]));
            std::thread::sleep(std::time::Duration::from_millis(550));
            drop(lock);
            let out = waiter.join().unwrap();
            assert!(receipt(&out, 0)["lockWaitMs"].as_u64().unwrap() > 0);
            assert!(String::from_utf8_lossy(&out.stderr)
                .contains(&format!("pdd prove (PID {})", std::process::id())));
        });
    }

    #[test]
    fn contrast_relocates_virtual_env_after_linking_and_keeps_pnpm_links() {
        let repo = setup(&[
            ("app", "bug"),
            (
                "pdd.json",
                r#"{"verify":{"test":"test -L node_modules && test -d node_modules/pkg"}}"#,
            ),
        ]);
        let root = repo.path();
        fs::write(root.join("app"), "fixed").unwrap();
        fs::create_dir_all(root.join(".venv/bin")).unwrap();
        fs::create_dir_all(root.join("node_modules/.pnpm/pkg/node_modules/pkg")).unwrap();
        std::os::unix::fs::symlink(".pnpm/pkg/node_modules/pkg", root.join("node_modules/pkg"))
            .unwrap();
        fs::write(root.join("node_modules/pkg/package.json"), "{}").unwrap();
        receipt(&prove(root, &["--isolated", "--include-untracked"]), 0);
        let test = r#"test "$VIRTUAL_ENV" = "$PWD/.venv" && test -d node_modules/pkg || exit 2; grep -q fixed app || { echo reproduced; exit 1; }"#;
        let output = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .current_dir(root)
            .env("VIRTUAL_ENV", root.join(".venv"))
            .args([
                "prove",
                "contrast",
                "--include-untracked",
                "--base",
                "main",
                "--json",
                "--test",
                test,
                "--expect",
                "reproduced",
            ])
            .output()
            .unwrap();
        let result = receipt(&output, 0);
        assert_eq!(result["proofScope"], "working-tree");
        assert_eq!(result["touchedFiles"], serde_json::json!(["app"]));
        assert_eq!(result["timeoutMinutes"], 10);
        assert!(root.join("node_modules/pkg").is_symlink());
    }

    #[test]
    fn retired_settings_warn_and_do_not_execute() {
        let repo = setup(&[(
            "pdd.json",
            r#"{"verify":{"report":"proof.json","mutation_command":"touch retired","test":"true"}}"#,
        )]);
        let output = prove(repo.path(), &[]);
        receipt(&output, 0);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains("verify.report") && stderr.contains("verify.mutation_command"),
            "{stderr}"
        );
        assert!(!repo.path().join("retired").exists());
    }

    #[test]
    fn branch_check_runs_only_with_explicit_worktree_trust() {
        let repo = setup(&[
            ("app.py", "before"),
            ("pdd.json", r#"{"verify":{"test":"true"}}"#),
        ]);
        let root = repo.path();
        fs::write(root.join("app.py"), "after").unwrap();
        fs::write(root.join("pdd.json"),r#"{"verify":{"test":"true","checks":[{"id":"unit","when":["app.py"],"run":"touch ran"}]}}"#).unwrap();
        for flags in [&[][..], &["--trust-base"][..]] {
            let result = receipt(&prove(root, flags), 3);
            assert_eq!(result["trustMode"], "base");
            assert_eq!(result["checks"], serde_json::json!([]));
            assert!(!root.join("ran").exists());
        }
        let result = receipt(&prove(root, &["--trust-worktree"]), 0);
        assert_eq!(result["trustMode"], "worktree");
        assert_eq!(result["checks"][0]["id"], "unit");
        assert!(root.join("ran").exists());
    }
}

#[test]
fn prove_cli_3854_proof_tiers_visible_and_native_only_floor() {
    let native_prompt = "---\nkind: native-only\nreason: Native host adapter.\n---\n\n# Native adapter\n\nWraps a host socket.\n";
    let (_tmp, root) = prove_repo(&[
        ("pdd.json", r#"{"verify":{"test":"true"}}"#),
        ("prompts/socket.prompt.md", native_prompt),
        (
            "src/socket.sh",
            "# Prompt: prompts/socket.prompt.md\necho v1\n",
        ),
    ]);
    prove_git(&root, &["checkout", "-q", "-b", "feat"]);
    prove_put(
        &root,
        "src/socket.sh",
        "# Prompt: prompts/socket.prompt.md\necho v2\n",
    );
    prove_git(&root, &["commit", "-qam", "edit native socket"]);

    // Human output without --verbose prints Proof tiers: and exits 3 for uncovered native-only boundary.
    let (code, out, err) = prove_pdd(&root, &["prove"], &[]);
    assert_eq!(code, 3, "out={out}\nerr={err}");
    assert!(
        out.contains(
            "Proof tiers: simulated=Proved, real-host run=Not proved, adversarial run=Not proved"
        ),
        "expected visible Proof tiers line without --verbose:\n{out}"
    );
    assert!(
        out.contains("[native-only-real-host-required]") && out.contains("src/socket.sh"),
        "expected native-only floor diagnostic:\n{out}"
    );

    // Binding a passing real-host check satisfies the floor and shows real-host run=Proved.
    prove_put(
        &root,
        "pdd.json",
        r#"{"verify":{"test":"true","checks":[{"id":"socket-real","tier":"real-host","when":["src/socket.sh"],"run":"sh src/socket.sh"}]}}"#,
    );
    let (code, out, err) = prove_pdd(&root, &["prove", "--trust-worktree"], &[]);
    assert_eq!(code, 0, "out={out}\nerr={err}");
    assert!(
        out.contains(
            "Proof tiers: simulated=Proved, real-host run=Proved, adversarial run=Not proved"
        ),
        "expected real-host run=Proved in default human output:\n{out}"
    );
}
