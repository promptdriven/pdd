//! Ports of JS lint tests that need the real `pdd` binary: test/core/lint/run-local-lint,
//! agnostic-matrix, repo-hygiene-lint, tier0-structural-lint, prompt-hygiene,
//! story-lint-scope-3642, scenario-hygiene, ai-lint-engine, cli, lint-compact-and-hints and
//! plain-prompts-and-frontmatter. Every run uses a temp HOME/state dir and no network.

use serde_json::{json, Value};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

struct Out {
    code: i32,
    stdout: String,
    stderr: String,
}

impl Out {
    fn json(&self) -> Value {
        serde_json::from_str(&self.stdout)
            .unwrap_or_else(|e| panic!("bad JSON ({e}): {}\n{}", self.stdout, self.stderr))
    }
    fn all(&self) -> String {
        format!("{}{}", self.stdout, self.stderr)
    }
}

impl std::fmt::Debug for Out {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "exit={} stdout={} stderr={}",
            self.code, self.stdout, self.stderr
        )
    }
}

struct Sandbox {
    _tmp: TempDir,
    scratch: PathBuf,
    repo: PathBuf,
    home: PathBuf,
    state: PathBuf,
    bin: PathBuf,
}

impl Sandbox {
    fn new() -> Self {
        let tmp = tempfile::tempdir().unwrap();
        let scratch = fs::canonicalize(tmp.path()).unwrap();
        let (repo, home, state, bin) = (
            scratch.join("repo"),
            scratch.join("home"),
            scratch.join("state"),
            scratch.join("bin"),
        );
        for d in [&repo, &home, &state, &bin] {
            fs::create_dir_all(d).unwrap();
        }
        Self {
            _tmp: tmp,
            scratch,
            repo,
            home,
            state,
            bin,
        }
    }

    fn write(&self, rel: &str, body: &str) {
        let abs = self.repo.join(rel);
        fs::create_dir_all(abs.parent().unwrap()).unwrap();
        fs::write(abs, body).unwrap();
    }

    fn write_json(&self, rel: &str, v: &Value) {
        self.write(
            rel,
            &format!("{}\n", serde_json::to_string_pretty(v).unwrap()),
        );
    }

    fn git(&self, args: &[&str]) {
        let out = Command::new("git")
            .args(["-c", "user.name=Test", "-c", "user.email=test@example.com"])
            .args(args)
            .current_dir(&self.repo)
            .env("HOME", &self.home)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "git {args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    fn init(&self, branch: &str) {
        self.git(&["init", "-q", "-b", branch]);
    }

    fn commit(&self, msg: &str) {
        self.git(&["add", "-A"]);
        self.git(&["commit", "-q", "-m", msg]);
    }

    fn fake_tool(&self, name: &str, script: &str) {
        let path = self.bin.join(name);
        fs::write(&path, script).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
        }
    }

    fn run(&self, args: &[&str]) -> Out {
        self.run_in(&self.repo, args, &[])
    }

    fn run_env(&self, args: &[&str], extra: &[(&str, &str)]) -> Out {
        self.run_in(&self.repo, args, extra)
    }

    fn run_in(&self, cwd: &Path, args: &[&str], extra: &[(&str, &str)]) -> Out {
        let path = format!(
            "{}:{}",
            self.bin.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
        cmd.args(args)
            .current_dir(cwd)
            .env_clear()
            .env("PATH", path)
            .env("HOME", &self.home)
            .env("PDD_STATE_DIR", &self.state)
            .env("PDD_RUNTIME_URL", "invalid")
            .env("PDD_NO_UPDATE_CHECK", "1");
        for (k, v) in extra {
            cmd.env(k, v);
        }
        let out = cmd.output().unwrap();
        Out {
            code: out.status.code().unwrap_or(-1),
            stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        }
    }
}

fn codes_at(doc: &Value, code: &str) -> Vec<String> {
    doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == code)
        .map(|f| f["path"].as_str().unwrap().to_string())
        .collect()
}

fn has_finding(doc: &Value, code: &str, path: &str) -> bool {
    codes_at(doc, code).iter().any(|p| p == path)
}

fn strs(v: &Value) -> Vec<String> {
    v.as_array()
        .map(|a| {
            a.iter()
                .filter_map(|x| x.as_str().map(String::from))
                .collect()
        })
        .unwrap_or_default()
}

const STORY_OK: &str = "# Calculate price\n\nAs a shopper, I want the price shown in cents, so that totals stay exact.\n\n## Acceptance criteria\n\n1. Passing 2 items prints 200 cents and exits with code 0.\n";

fn price_repo() -> Sandbox {
    let s = Sandbox::new();
    s.init("main");
    s.write(
        "prompts/price.prompt.md",
        "# Price\n\nOwn `src/price.mjs`. Compute price in integer cents.\n\n## Dependencies\nNone.\n",
    );
    s.write(
        "src/price.mjs",
        "// Generated from prompts/price.prompt.md.\nexport const price = n => n * 100;\n",
    );
    s.write("user_stories/price.md", STORY_OK);
    s.commit("init");
    s
}

fn scenario(story: &str, entry: &str, op: &str, text: &str) -> Value {
    let cid = pdd_core::scenario::criterion_content_id(text, story);
    json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "story_path": story,
        "criteria": [{"id": cid, "text": text}],
        "initial_world": {},
        "simulation": {},
        "steps": [{
            "step_id": "s1",
            "entry_path": entry,
            "operation": op,
            "input": {},
            "checks": [{"criterion_id": cid, "target": "result", "path": "/ok", "op": "equals", "value": true}]
        }]
    })
}

// test/core/lint/run-local-lint.test.mjs (test 1)
#[test]
fn local_lint_offline_summary_json_schema_and_zero_state_files() {
    let s = price_repo();
    for args in [&["lint"][..], &["lint", "--local"][..]] {
        let r = s.run(args);
        assert_eq!(r.code, 0, "{r:?}");
        let want_err = if args.contains(&"--local") {
            "Note: --local is deprecated; plain 'pdd lint' is offline by default.\n"
        } else {
            ""
        };
        assert_eq!(r.stderr, want_err);
        assert_eq!(
            r.stdout,
            "Lint OK: 1 prompt, 1 Story, 0 tests (0 errors, 0 warnings)\n"
        );
    }
    assert_eq!(
        fs::read_dir(&s.state).unwrap().count(),
        0,
        "local lint writes 0 state files"
    );
    let r = s.run(&["lint", "--json"]);
    assert_eq!((r.code, r.stderr.as_str()), (0, ""), "{r:?}");
    let doc = r.json();
    assert_eq!(doc["schema_version"], "pdd.local-lint.v1");
    assert_eq!(doc["ok"], true);
    assert_eq!(doc["exit_code"], 0);
    assert_eq!(doc["local_only"], true);
    assert_eq!(
        doc["counts"],
        json!({"prompts": 1, "stories": 1, "tests": 0, "drawings": 0, "scenarios": 0})
    );
    assert_eq!(doc["problems"], json!([]));
    assert_eq!(doc["warnings"], json!([]));
}

// test/core/lint/run-local-lint.test.mjs (test 2)
#[test]
fn lint_diff_conflict_marker_ignores_lint_commands_and_bad_ref_exits_2() {
    let s = price_repo();
    s.write(
        "test/price.test.mjs",
        "<<<<<<< HEAD\nconst a = 1;\n=======\nconst a = 2;\n>>>>>>> main\n",
    );
    let r = s.run(&["lint", "--diff", "main"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(r.stderr.contains("[diff-conflict-marker]"), "{r:?}");
    assert!(r.stderr.contains("Rerun: `pdd lint --diff`"), "{r:?}");

    s.write("test/price.test.mjs", "test('clean', () => {});\n");
    let marker = s.scratch.join("lint-command-ran");
    s.write_json(
        "pdd.json",
        &json!({"lint": {"commands": [format!("touch {}", marker.display())]}}),
    );
    s.git(&["add", "pdd.json"]);
    let r = s.run(&["lint"]);
    assert_eq!(r.code, 0, "{r:?}");
    assert!(
        r.stdout
            .contains("Note: pdd.json: \"lint.commands\" is ignored"),
        "{r:?}"
    );
    assert!(!marker.exists(), "lint.commands must never run");

    for args in [
        &["lint", "--diff", "does-not-exist-ref"][..],
        &["lint", "--diff", "does-not-exist-ref", "--json"][..],
    ] {
        let r = s.run(args);
        assert_eq!(r.code, 2, "{r:?}");
        assert!(r.all().contains("does-not-exist-ref"), "{r:?}");
    }
}

// test/core/lint/agnostic-matrix.test.mjs (Matrix 1) + test-inventory.test.mjs
#[test]
fn lint_diff_focus_markers_and_prompt_headers_across_languages() {
    let s = Sandbox::new();
    let files: &[(&str, &str)] = &[
        ("prompts/pricing.prompt.md", "# Pricing\n\n| Operation | Input | Output | Calls |\n|---|---|---|---|\n| `quote` | `items` | `cents` | None (pure) |\n"),
        ("prompts/calc.prompt.md", "# Calc\n\nCompute arithmetic.\n"),
        ("prompts/engine.prompt.md", "# Engine\n\nRun Rust engine.\n"),
        ("prompts/kernel.prompt.md", "# Kernel\n\nLow-level C kernel.\n"),
        ("prompts/boot.prompt.md", "# Boot\n\nAssembly boot stub.\n"),
        ("prompts/query.prompt.md", "# Query\n\nSQL and Haskell query.\n"),
        ("src/pricing.ts", "// Prompt: prompts/pricing.prompt.md\nexport const quote = (n: number) => n * 100;\n"),
        ("app/calc.py", "# Prompt: prompts/calc.prompt.md\ndef add(a, b):\n    return a + b\n"),
        ("src/lib.rs", "// Prompt: prompts/engine.prompt.md\npub fn run() -> i32 { 1 }\n"),
        ("pkg/calc.go", "// Prompt: prompts/calc.prompt.md\npackage calc\nfunc Add(a, b int) int { return a + b }\n"),
        ("src/kernel.c", "/* Prompt: prompts/kernel.prompt.md */\nint main(void) { return 0; }\n"),
        ("arch/boot.asm", "; Prompt: prompts/boot.prompt.md\nsection .text\n"),
        ("arch/boot.s", "; Prompt: prompts/boot.prompt.md\n.globl _start\n"),
        ("src/Main.hs", "-- Prompt: prompts/query.prompt.md\nmain = putStrLn \"ok\"\n"),
        ("db/query.sql", "-- Prompt: prompts/query.prompt.md\nSELECT 1;\n"),
        ("pyproject.toml", "[project]\nname = \"demo\"\nversion = \"0.1.0\"\n"),
        ("test/model.test.js", "const fit = (x, y) => x + y;\nconst m = fit(1, 2);\n"),
        ("tests/test_app.py", "def test_add():\n    assert 1 + 1 == 2\n"),
        ("tests/integration_test.rs", "#[test]\n#[ignore]\nfn slow_case() { assert_eq!(1, 1); }\n"),
        ("pkg/calc_test.go", "package calc\nimport \"testing\"\nfunc TestSkip(t *testing.T) { t.Skip(\"pending\") }\n"),
        ("spec/calc_spec.rb", "RSpec.describe 'calc' do\n  it 'adds' do\n    expect(1 + 1).to eq(2)\n  end\nend\n"),
    ];
    for (rel, body) in files {
        s.write(rel, body);
    }
    s.init("main");
    s.commit("init");

    // Untracked local .venv and a pyproject edit stay clean.
    s.write(".venv/bin/python", "#!/bin/sh\nexit 0\n");
    s.write(".venv/bin/pytest", "#!/bin/sh\nexit 0\n");
    s.write(
        "pyproject.toml",
        "[project]\nname = \"demo\"\nversion = \"0.2.0\"\n",
    );
    for args in [
        &["lint", "--json"][..],
        &["lint", "--diff", "main", "--json"][..],
    ] {
        let r = s.run(args);
        assert_eq!(r.code, 0, "{args:?} {r:?}");
        assert_eq!(r.json()["ok"], true);
        assert_eq!(r.json()["problems"], json!([]));
    }

    s.write("test/model.test.js", "fit('focused test', () => {});\n");
    s.write(
        "tests/test_app.py",
        "@pytest.mark.only\ndef test_focused():\n    assert True\n",
    );
    s.write(
        "spec/calc_spec.rb",
        "RSpec.describe 'calc' do\n  it 'focused', focus: true do\n  end\n  fit 'focused2' do\n  end\nend\n",
    );
    let r = s.run(&["lint", "--diff", "main", "--json"]);
    assert_eq!(r.code, 1, "{r:?}");
    let focus = codes_at(&r.json(), "diff-focus-only");
    for p in [
        "test/model.test.js",
        "tests/test_app.py",
        "spec/calc_spec.rb",
    ] {
        assert!(focus.iter().any(|x| x == p), "{p}: {focus:?}");
    }

    // Broken prompt headers in assembly and SQL are caught by plain lint.
    s.write(
        "arch/boot.asm",
        "; Prompt: prompts/deleted-boot.prompt.md\nsection .text\n",
    );
    s.write(
        "db/query.sql",
        "-- Prompt: prompts/deleted-query.prompt.md\nSELECT 1;\n",
    );
    let r = s.run(&["lint", "--json"]);
    assert_eq!(r.code, 1, "{r:?}");
    let broken = codes_at(&r.json(), "broken-prompt-header");
    for p in ["arch/boot.asm", "db/query.sql"] {
        assert!(broken.iter().any(|x| x == p), "{p}: {broken:?}");
    }
}

// test/core/lint/agnostic-matrix.test.mjs (Matrix 2) + svg-layout.test.mjs
#[test]
fn lint_counts_nested_drawings_and_fails_unsafe_svg() {
    let s = Sandbox::new();
    let valid = "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 800 600\">\n  <image href=\"data:image/png;base64,iVBORw0KGgo=\" width=\"24\" height=\"24\"/>\n  <rect width=\"800\" height=\"600\" fill=\"#fff\"/>\n</svg>\n";
    s.write(
        "packages/api/prompts/orders.prompt.md",
        "# Orders API\n\nOwn `packages/api/src/orders.ts`.\n",
    );
    s.write(
        "packages/api/src/orders.ts",
        "// Prompt: packages/api/prompts/orders.prompt.md\nexport const listOrders = () => [];\n",
    );
    s.write(
        "apps/web/prompts/home.prompt.md",
        "# Home Screen\n\n![Home desktop](../views/home.ui.svg)\n![Home mobile](../views/home-mobile.ui.svg)\n",
    );
    s.write("apps/web/views/home.ui.svg", valid);
    s.write("apps/web/views/home-mobile.ui.svg", valid);
    s.init("main");
    s.commit("init");

    let r = s.run(&["lint", "--json"]);
    assert_eq!(r.code, 0, "{r:?}");
    let doc = r.json();
    assert_eq!(doc["ok"], true);
    assert_eq!(doc["counts"]["prompts"], 2);
    assert_eq!(doc["counts"]["drawings"], 2);

    let r = s.run(&[
        "lint",
        "--ai",
        "--ai-emit-pack",
        "packages/api/prompts/orders.prompt.md",
    ]);
    assert_eq!(r.code, 0, "{r:?}");
    let targets: Vec<String> = r.json()["targets"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| t["path"].as_str().unwrap().to_string())
        .collect();
    assert_eq!(targets, vec!["packages/api/prompts/orders.prompt.md"]);

    for bad in [
        "<!DOCTYPE svg>\n<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 100 100\"/>\n",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 100 100\"><script>alert(1)</script></svg>\n",
        "<!DOCTYPE svg [<!ENTITY x \"y\">]><svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 100 100\"><text>&x;</text></svg>\n",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 100 100\"><image href=\"data:image/svg+xml;base64,PHN2Zz4=\"/></svg>\n",
    ] {
        s.write("apps/web/views/home.ui.svg", bad);
        let r = s.run(&["lint", "--json"]);
        assert_eq!(r.code, 1, "{bad}: {r:?}");
        assert!(r.json()["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "svg-unsafe-content" && f["severity"] == "error"));
    }
}

// test/core/lint/agnostic-matrix.test.mjs (Matrix 3)
#[test]
fn lint_unicode_crlf_fenced_conflicts_eof_table_and_utf16() {
    let s = Sandbox::new();
    s.write("prompts/café.prompt.md", "# Café\r\n\r\nSee [Guide](<my guide.prompt.md>) and [PR](../../pull/12) and [Issue](../../issues/5).\r\n\r\n```diff\r\n<<<<<<< HEAD\r\na\r\n=======\r\nb\r\n>>>>>>> main\r\n```\r\n");
    s.write(
        "prompts/my guide.prompt.md",
        "# My Guide\r\n\r\nPlain rules.\r\n",
    );
    s.write(
        "docs/guide.rst",
        "Installation Guide\n==================\n\nRun pdd lint.\n",
    );
    s.write(
        "user_stories/NOTES.md",
        "# Reviewer Notes\n\nBackground context only.\n",
    );
    s.init("main");
    s.commit("init");

    let r = s.run(&["lint", "--json"]);
    assert_eq!(r.code, 0, "{r:?}");
    let doc = r.json();
    assert_eq!(doc["problems"], json!([]));
    assert!(!doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .any(|f| f["path"] == "user_stories/NOTES.md"));

    s.write(
        "prompts/café.prompt.md",
        "# Café\r\n\r\nUpdated café prose with [Guide](<my guide.prompt.md>).\r\n",
    );
    s.write(
        "docs/guide.rst",
        "Installation Guide\n==================\n\nUpdated guide.\n",
    );
    let r = s.run(&["lint", "--diff", "main", "--json"]);
    assert_eq!(r.code, 0, "{r:?}");
    assert_eq!(r.json()["ok"], true);

    s.write(
        "prompts/my guide.prompt.md",
        "# My Guide\n\n| A | B |\n|---|---|\n| 1 | cut\n",
    );
    let r = s.run(&["lint", "--json"]);
    assert_eq!(r.code, 0, "{r:?}");
    assert!(r.json()["findings"]
        .as_array()
        .unwrap()
        .iter()
        .any(|f| f["code"] == "truncated-markdown-table" && f["severity"] == "warn"));
    s.write("prompts/my guide.prompt.md", "# My Guide\n\nClean.\n");

    s.write(
        "prompts/café.prompt.md",
        "# Café\n\n<<<<<<< HEAD\nRule A\n=======\nRule B\n>>>>>>> main\n",
    );
    let r = s.run(&["lint", "--json"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(has_finding(
        &r.json(),
        "conflict-marker",
        "prompts/café.prompt.md"
    ));
    s.write("prompts/café.prompt.md", "# Café\n\nClean.\n");

    let mut utf16 = vec![0xff, 0xfe];
    for u in "# UTF16 prompt\n".encode_utf16() {
        utf16.extend_from_slice(&u.to_le_bytes());
    }
    fs::write(s.repo.join("prompts/utf16.prompt.md"), utf16).unwrap();
    let r = s.run(&["lint", "--json"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(has_finding(
        &r.json(),
        "file-not-utf8",
        "prompts/utf16.prompt.md"
    ));
}

// test/core/lint/agnostic-matrix.test.mjs (Matrix 4)
#[test]
fn lint_diff_base_on_zero_commit_custom_trunk_detached_and_bad_ref() {
    let s0 = Sandbox::new();
    s0.write("prompts/a.prompt.md", "# A\n\nRule A.\n");
    s0.init("main");
    let r = s0.run(&["lint", "--diff", "--json"]);
    assert_eq!(r.code, 0, "{r:?}");
    let doc = r.json();
    assert_eq!(doc["ok"], true);
    assert!(
        !strs(&doc["notes"]).is_empty(),
        "0-commit repo emits a note: {r:?}"
    );

    let s1 = Sandbox::new();
    s1.write("prompts/a.prompt.md", "# A\n\nRule A.\n");
    s1.init("trunk");
    s1.commit("init");
    s1.write("prompts/a.prompt.md", "# A\n\nRule A updated.\n");
    let r = s1.run(&["lint", "--diff", "--json"]);
    assert_eq!(r.code, 0, "{r:?}");
    assert_eq!(r.json()["ok"], true);
    s1.git(&["checkout", "-q", "--detach", "HEAD"]);
    let r = s1.run(&["lint", "--diff", "--json"]);
    assert_eq!(r.code, 0, "{r:?}");
    assert_eq!(r.json()["ok"], true);
    let r = s1.run(&["lint", "--diff", "nope"]);
    assert_eq!(r.code, 2, "{r:?}");
}

// test/core/lint/agnostic-matrix.test.mjs (Matrix 8)
#[test]
fn lint_harmless_edit_invariance_fault_control_and_help_forms() {
    let s = Sandbox::new();
    s.write("prompts/app.prompt.md", "# App\n\nReturn greeting.\n");
    s.write(
        "src/app.mjs",
        "// Prompt: prompts/app.prompt.md\nexport const greet = () => \"hi\";\n",
    );
    s.init("main");
    s.commit("init");
    let before = s.run(&["lint", "--json"]).json();
    assert_eq!(before["ok"], true);
    s.write(
        "prompts/app.prompt.md",
        "# App\n\nReturn a friendly greeting.\n",
    );
    s.write(
        "src/app.mjs",
        "// Prompt: prompts/app.prompt.md\n// Harmless comment.\nexport const greet = () => \"hi\";\n",
    );
    let after = s.run(&["lint", "--json"]).json();
    assert_eq!(after["ok"], before["ok"]);
    assert_eq!(
        after["findings"].as_array().unwrap().len(),
        before["findings"].as_array().unwrap().len()
    );
    s.write(
        "src/app.mjs",
        "// Prompt: prompts/nonexistent.prompt.md\nexport const greet = () => \"hi\";\n",
    );
    let r = s.run(&["lint", "--json"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert_eq!(r.json()["ok"], false);

    let help = s.run(&["lint", "--help"]);
    assert_eq!(help.code, 0, "{help:?}");
    assert!(help.stdout.contains("pdd lint [TARGET...]"), "{help:?}");
    assert!(
        help.stdout.contains("pdd lint --ai [TARGET...]"),
        "{help:?}"
    );
    for hidden in ["--remote", "--codex", "--emit-v1"] {
        assert!(!help.stdout.contains(hidden), "{hidden}: {help:?}");
    }
    let all = s.run(&["lint", "--help", "--all"]);
    assert_eq!(all.code, 0, "{all:?}");
    assert!(all.stdout.contains("pdd lint --remote"), "{all:?}");
}

// test/repo-hygiene-lint.test.mjs (3499) + test/core/lint/lint-config.test.mjs
#[test]
fn lint_config_disables_promotes_and_refuses_invalid_rules() {
    let s = Sandbox::new();
    s.write(
        "prompts/calc.prompt.md",
        "# Calc\n\nOwn `src/calc.mjs`. Compute tax in cents.\n\n## Dependencies\n- [Other](other.prompt.md)\n\n| A | B |\n|---|---|\n| 1 | 2\n",
    );
    s.write(
        "prompts/other.prompt.md",
        "# Other\n\n## Dependencies\n- [Calc](calc.prompt.md)\n",
    );
    s.write(
        "src/calc.mjs",
        "// Generated from prompts/calc.prompt.md\nexport const calcTax = n => n;\n",
    );
    s.init("main");
    s.commit("init");

    let r = s.run(&["lint", "--local", "--json"]);
    assert_eq!(r.code, 0, "{r:?}");
    let warnings = strs(&r.json()["warnings"]);
    assert!(warnings.iter().any(|w| w.starts_with("Warning:")
        && w.contains("prompts/calc.prompt.md:")
        && w.contains("[truncated-markdown-table]")));
    assert!(warnings
        .iter()
        .any(|w| w.contains("[prompt-dependency-cycle]")));

    s.write_json(
        "pdd.json",
        &json!({"lint": {"disable": ["prompt-dependency-cycle"], "rules": {"truncated-markdown-table": "error"}}}),
    );
    let r = s.run(&["lint", "--local", "--json"]);
    assert_eq!(r.code, 1, "{r:?}");
    let doc = r.json();
    assert_eq!(
        (doc["ok"].clone(), doc["exit_code"].clone()),
        (json!(false), json!(1))
    );
    assert!(strs(&doc["problems"])
        .iter()
        .any(|p| p.starts_with("Error:") && p.contains("[truncated-markdown-table]")));
    assert!(!strs(&doc["warnings"])
        .iter()
        .any(|w| w.contains("[prompt-dependency-cycle]")));
    let r = s.run(&["lint", "--local"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(r.stderr.contains("[truncated-markdown-table]") && r.stderr.contains("Error:"));

    let bad = json!({"lint": {"rules": {"truncated-markdown-table": "bogus"}}});
    s.write_json("pdd.json", &bad);
    let r = s.run(&["lint"]);
    assert_eq!(r.code, 1, "{bad}: {r:?}");
    assert!(r.stderr.contains("[lint-config-invalid]"), "{r:?}");

    s.write_json("pdd.json", &json!({"lint": {"scenario": {"max_steps": 0}}}));
    let r = s.run(&["lint"]);
    assert_eq!(r.code, 0, "{r:?}");
    assert!(
        r.stdout
            .contains("Note: pdd.json: \"lint.scenario\" is ignored by pdd lint."),
        "{r:?}"
    );
    s.write("pdd.json", "{ \"lint\": ");
    let r = s.run(&["lint", "--json"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(has_finding(&r.json(), "invalid-json", "pdd.json"), "{r:?}");
}

// test/repo-hygiene-lint.test.mjs (3453, 3574) + test/cli.test.mjs (3578)
#[test]
fn lint_local_advisory_warnings_story_scope_and_removed_flags() {
    let s = Sandbox::new();
    s.write("prompts/clean.prompt.md", "# Clean order\n\nOwn `src/clean.mjs`. Compute order total in cents.\n\n## Dependencies\n\nNone.\n");
    s.write(
        "src/clean.mjs",
        "// Generated from prompts/clean.prompt.md\nexport const clean = () => 100;\n",
    );
    s.write("user_stories/clean-order.md", "# Clean order\n\nAs a customer, I want my order total in cents, so that I know the price.\n\n## Acceptance criteria\n\n1. Ordering 1 item returns 100 cents.\n");
    s.write_json(
        "tests/clean-order.json",
        &scenario(
            "user_stories/clean-order.md",
            "prompts/clean.prompt.md",
            "clean",
            "Ordering 1 item returns 100 cents.",
        ),
    );
    s.write(
        "prompts/trunc-table.prompt.md",
        "# Trunc\n\n| A | B |\n|---|---|\n| 1 | 2\n",
    );
    s.write("user_stories/bad.md", "# Bad story\n\nAs a shopper, I want a fence.\n\n## Acceptance criteria\n\n1. Check 1 returns 1.\n\n```json\n{\"cut\": true\n");
    s.write_json(
        "tests/bad.json",
        &scenario(
            "user_stories/bad.md",
            "prompts/clean.prompt.md",
            "price",
            "Check 1 returns 1.",
        ),
    );
    s.init("main");
    s.commit("init");

    let r = s.run(&["lint", "--local", "user_stories/clean-order.md", "--json"]);
    assert_eq!(r.code, 0, "{r:?}");
    assert!(!strs(&r.json()["warnings"])
        .iter()
        .any(|w| w.contains("trunc-table") || w.contains("bad.md")));

    let r = s.run(&["lint", "--local", "user_stories/bad.md"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(
        r.stderr.contains("user_stories/bad.md") && r.stderr.contains("[truncated-markdown-fence]")
    );
    let r = s.run(&["lint", "--local", "--json"]);
    assert_eq!(r.code, 1, "{r:?}");
    let doc = r.json();
    assert!(strs(&doc["warnings"])
        .iter()
        .any(|w| w.starts_with("Warning:")
            && w.contains("prompts/trunc-table.prompt.md:")
            && w.contains("[truncated-markdown-table]")));

    for removed in [&["lint", "--codex"][..], &["lint", "--emit-v1"][..]] {
        let r = s.run(removed);
        assert_eq!(r.code, 2, "{removed:?}: {r:?}");
    }
}

#[test]
fn migrate_names_numbered_checks_while_lint_stays_read_only() {
    let s = Sandbox::new();
    s.write("prompts/calc.prompt.md", "# Calc\n\nAdd two integers.\n");
    s.write("user_stories/calc.md", "# Calc\n\nAs a user, I want sums computed.\n\n## Acceptance criteria\n\n1. Adding 2 and 3 returns 5.\n");
    s.write_json(
        "tests/calc.json",
        &json!({
            "schema_version": "pdd.scenario.short.v1",
            "story_path": "user_stories/calc.md",
            "entry_path": "prompts/calc.prompt.md",
            "steps": [{"op": "add", "input": {"a": 2, "b": 3}, "checks": [["1", "result", "/sum", "=", 5]]}]
        }),
    );
    s.init("main");
    s.commit("init");
    let before = fs::read_to_string(s.repo.join("tests/calc.json")).unwrap();
    let r = s.run(&["lint"]);
    assert_eq!(r.code, 0, "{r:?}");
    assert_eq!(
        fs::read_to_string(s.repo.join("tests/calc.json")).unwrap(),
        before
    );
    let r = s.run(&["migrate"]);
    assert_eq!(r.code, 0, "{r:?}");
    let converted = fs::read_to_string(s.repo.join("tests/calc.json")).unwrap();
    let doc: Value = serde_json::from_str(&converted).unwrap();
    assert!(doc.get("schema_version").is_none());
    assert_eq!(
        doc["steps"][0]["checks"]["adding-2-and"],
        json!([["result", "/sum", "=", 5]])
    );
    assert_eq!(s.run(&["migrate"]).code, 0);
    assert_eq!(
        fs::read_to_string(s.repo.join("tests/calc.json")).unwrap(),
        converted
    );
}

// test/core/lint/prompt-hygiene.test.mjs + tier0-structural-lint.test.mjs + test/cli.test.mjs (3578)
#[test]
fn lint_structural_headers_dependency_links_cycles_and_story_criteria() {
    let s = Sandbox::new();
    s.write(
        "prompts/ok.prompt.md",
        "# Ok\n\nOwn `src/ok.mjs`.\n\n## Dependencies\nNone.\n",
    );
    s.write(
        "src/ok.mjs",
        &format!(
            "// Generated from prompts/ok.prompt.md (sha256: {}).\nexport const ok = () => 1;\n",
            "0".repeat(64)
        ),
    );
    s.write(
        "src/orphan.mjs",
        "// Generated from prompts/deleted-module.prompt.md.\nexport const orphan = () => 0;\n",
    );
    s.write("src/pkg/index.mjs", "export const x = 1;\n");
    s.write(
        "prompts/a.prompt.md",
        "# A\n\n## Dependencies\n- [B](b.prompt.md)\n- [pkg dir](../src/pkg)\n- [missing](ghost.prompt.md)\n",
    );
    s.write(
        "prompts/b.prompt.md",
        "# B\n\n## Dependencies\n- [A](a.prompt.md)\n",
    );
    s.write("prompts/intake.prompt.md", "# Intake\n\n## Ports\n- For the Document shape see [review](intake-review.prompt.md).\n\n## Dependencies\nNone.\n");
    s.write(
        "prompts/intake-review.prompt.md",
        "# Intake review\n\n## Dependencies\n- [Intake](intake.prompt.md)\n",
    );
    s.write(
        "prompts/checkout.prompt.md",
        "# Checkout\n\nPrint receipt.\n",
    );
    s.write("user_stories/domain-rich.md", "# Inspect opcode on macOS (Apple Silicon)\n\nAs a hardware engineer, I want `draft => published` status and opcode `0x38` AST bitmask shown for `0123456789abcdef0123456789abcdef01234567`.\n\n## Acceptance criteria\n\n1. Shows \"0x38\" and exits with code 0.\n");
    s.write(
        "user_stories/NOTES.md",
        "# Release notes\n\nBackground context for reviewers.\n",
    );
    s.write(
        "pdd/stories/no-criteria.md",
        "# Missing criteria\n\nAs a shopper, I want a receipt printed after checkout.\n",
    );
    s.write_json(
        "tests/no-criteria.json",
        &json!({
            "schema_version": "pdd.scenario.short.v1",
            "story_path": "pdd/stories/no-criteria.md",
            "entry_path": "prompts/checkout.prompt.md",
            "steps": [{"id": "s1", "op": "checkout", "input": {}, "checks": {"1": [["result", "/ok", "=", true]]}}]
        }),
    );
    s.write("prompts/delivery.prompt.md", "# Reply delivery\n\n## Operations\n\n| Operation | Input | Output | Error codes | Calls |\n|---|---|---|---|---|\n| `label` | `status` | `control` | None (unknown inputs fail closed) | None (pure lookup) |\n");
    s.init("main");
    s.commit("init");

    let r = s.run(&["lint", "--json"]);
    assert_eq!(r.code, 1, "{r:?}");
    let doc = r.json();
    let findings = doc["findings"].as_array().unwrap();
    let by =
        |code: &str| -> Vec<&Value> { findings.iter().filter(|f| f["code"] == code).collect() };

    let broken = by("broken-prompt-header");
    assert_eq!(broken.len(), 1, "{broken:?}");
    assert_eq!(broken[0]["path"], "src/orphan.mjs");
    assert_eq!(broken[0]["severity"], "error");
    let msg = broken[0]["message"].as_str().unwrap();
    assert!(
        msg.contains("prompts/deleted-module.prompt.md")
            && msg.contains("Fix:")
            && msg.contains("Rerun: `pdd lint"),
        "{msg}"
    );
    assert!(strs(&doc["problems"])
        .iter()
        .any(|e| e.contains("Error: prompt ownership: src/orphan.mjs:1 [broken-prompt-header]")));

    let deps = by("broken-dependency-link");
    assert_eq!(deps.len(), 1, "directory link must pass: {deps:?}");
    assert!(deps[0]["message"]
        .as_str()
        .unwrap()
        .contains("prompts/ghost.prompt.md"));
    let cycles = by("prompt-dependency-cycle");
    assert_eq!(cycles.len(), 1, "prose links create no cycle: {cycles:?}");
    assert_eq!(cycles[0]["severity"], "warn");
    let cyc = cycles[0]["message"].as_str().unwrap();
    assert!(
        cyc.contains("a.prompt.md") && cyc.contains("b.prompt.md") && !cyc.contains("intake"),
        "{cyc}"
    );

    assert!(!findings
        .iter()
        .any(|f| f["path"] == "user_stories/domain-rich.md"));
    assert!(!findings
        .iter()
        .any(|f| f["path"] == "prompts/delivery.prompt.md"));
    assert!(!strs(&doc["warnings"])
        .iter()
        .any(|w| w.contains("user_stories/NOTES.md")));
    assert!(!strs(&doc["problems"])
        .iter()
        .any(|e| e.contains("user_stories/NOTES.md")));
    assert!(strs(&doc["problems"])
        .iter()
        .any(|e| e.contains("pdd/stories/no-criteria.md")
            && e.contains("[story-missing-criteria]")
            && e.contains("Fix:")));
}

// test/core/lint/tier0-structural-lint.test.mjs (Improvement 5, Wave 2 Check 1)
#[test]
fn lint_summary_counts_drawings_and_invalid_app_map_fails_closed() {
    let s = Sandbox::new();
    s.write(
        "prompts/app.prompt.md",
        "# App\n\n![Screen](app.ui.svg)\n\n## Dependencies\nNone.\n",
    );
    s.write("prompts/app.ui.svg", "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 400 200\"><rect width=\"400\" height=\"200\"/></svg>\n");
    s.write("user_stories/app.md", "# App story\n\nAs a visitor, I want the screen rendered.\n\n## Acceptance criteria\n\n1. Renders app.\n");
    s.write_json(
        "tests/app.json",
        &scenario(
            "user_stories/app.md",
            "prompts/app.prompt.md",
            "render",
            "Renders app.",
        ),
    );
    s.write_json(
        "app-map.json",
        &json!({"schema_version": "prompt-runtime.app-map.v1", "name": "App", "screens": [{"id": "home", "prompt_path": "prompts/app.prompt.md"}]}),
    );
    s.init("main");
    s.commit("init");
    let r = s.run(&["lint"]);
    assert_eq!((r.code, r.stderr.as_str()), (0, ""), "{r:?}");
    assert_eq!(
        r.stdout,
        "Warning: Run pdd migrate to switch to named criteria\nLint OK: 1 prompt, 1 Story, 1 test, 1 drawing (0 errors, 1 warning)\n"
    );

    s.write(
        "prompts/app.prompt.md",
        "# App\n\n```json\n{\"cut\": true\n",
    );
    let r = s.run(&["lint"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(r.stderr.contains("[truncated-markdown-fence]"));
    assert!(
        r.stdout
            .contains("Lint FAILED: 1 prompt, 1 Story, 1 test (1 error, 1 warning)"),
        "{r:?}"
    );

    s.write("prompts/app.prompt.md", "# App\n\n## Dependencies\nNone.\n");
    s.write("app-map.json", "{ \"name\": \"Snake\", broken }\n");
    let r = s.run(&["lint"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(r.stderr.contains("app-map.json:1 [invalid-json]"), "{r:?}");
}

// test/core/lint/story-lint-scope-3642.test.mjs (Tests A and B)
#[test]
fn story_lint_domain_story_clean_and_criteria_warn_vs_error() {
    let s = Sandbox::new();
    s.write("user_stories/model-release.md", "# Publish pinned model on macOS (Apple Silicon)\n\nAs a release engineer running macOS (Apple Silicon), I want to inspect opcode `0x38` AST bitmask flags and promote a release `draft => published`, so that exact revisions ship predictably.\n\n## Acceptance criteria\n\n1. Promoting pinned commit `0123456789abcdef0123456789abcdef01234567` transitions status `draft => published` and exits with code 0.\n2. CLI output shows platform \"macOS (Apple Silicon)\", opcode `0x38`, and AST bitmask summary.\n\n```text\nstate: draft => published\n```\n");
    s.init("main");
    s.commit("init");
    for args in [&["lint", "--local"][..], &["lint"][..]] {
        let r = s.run(args);
        let want_err = if args.contains(&"--local") {
            "Note: --local is deprecated; plain 'pdd lint' is offline by default.\n"
        } else {
            ""
        };
        assert_eq!((r.code, r.stderr.as_str()), (0, want_err), "{r:?}");
        assert!(
            r.stdout
                .contains("Lint OK: 0 prompts, 1 Story, 0 tests (0 errors, 0 warnings)"),
            "{r:?}"
        );
    }

    s.write(
        "prompts/checkout.prompt.md",
        "# Checkout\n\nSend receipt.\n",
    );
    s.write("user_stories/no-criteria.md", "# Missing acceptance section\n\nAs a shopper, I want a receipt emailed after purchase, so that I keep a record.\n");
    let r = s.run(&["lint", "--local"]);
    assert_eq!(r.code, 0, "{r:?}");
    assert!(
        !r.stdout.contains("[story-no-criteria]"),
        "unpaired narrative Story should not warn: {r:?}"
    );

    s.write_json(
        "tests/no-criteria.json",
        &json!({
            "schema_version": "pdd.scenario.short.v1",
            "story_path": "user_stories/no-criteria.md",
            "entry_path": "prompts/checkout.prompt.md",
            "steps": [{"id": "s1", "op": "checkout", "input": {}, "checks": {"1": [["result", "/ok", "=", true]]}}]
        }),
    );
    let r = s.run(&["lint", "--local"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(
        r.stderr.contains("user_stories/no-criteria.md")
            && r.stderr.contains("[story-missing-criteria]"),
        "{r:?}"
    );
    s.write("user_stories/no-criteria.md", "# Empty acceptance section\n\nAs a shopper, I want a receipt.\n\n## Acceptance criteria\n\n```text\n1. Not an acceptance item inside a fence\n```\n");
    let r = s.run(&["lint", "--local"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(r.stderr.contains("[story-missing-criteria]"), "{r:?}");
    s.write("user_stories/no-criteria.md", "# Complete story\n\nAs a shopper, I want a receipt emailed after purchase, so that I keep a record.\n\n## Acceptance criteria\n\n1. Completing checkout emails a receipt.\n");
    let r = s.run(&["lint", "--local", "--json"]);
    assert_eq!(r.code, 0, "{r:?}");
    assert_eq!(r.json()["problems"], json!([]));
    assert_eq!(
        r.json()["warnings"],
        json!(["Warning: Run pdd migrate to switch to named criteria"])
    );
}

// test/core/lint/story-lint-scope-3642.test.mjs (Test C)
#[test]
fn duplicate_owner_ignores_prose_mentions_and_flags_explicit_owners() {
    let s = Sandbox::new();
    s.write("model-manifest.json", "{\"models\": [\"alpha\"]}\n");
    s.write("scripts/probe.py", "def probe():\n    return True\n");
    for i in 1..=12 {
        s.write(&format!("prompts/worker-{i}.prompt.md"), &format!("# Worker {i}\n\nOwn `src/worker_{i}.py` while reading `model-manifest.json` and invoking `scripts/probe.py`.\n\n## Dependencies\n\nNone.\n"));
        s.write(
            &format!("src/worker_{i}.py"),
            &format!("# Prompt: prompts/worker-{i}.prompt.md\n\ndef run():\n    return {i}\n"),
        );
    }
    s.init("main");
    s.commit("init");
    for args in [&["lint", "--local", "--json"][..], &["lint", "--json"][..]] {
        let r = s.run(args);
        assert_eq!(r.code, 0, "{r:?}");
        assert_eq!(r.json()["problems"], json!([]));
        assert_eq!(
            r.json()["warnings"],
            json!([]),
            "no duplicate-owner noise from prose"
        );
    }
    s.write("src/foo.py", "# Prompt: prompts/worker-1.prompt.md\n# Prompt: prompts/worker-2.prompt.md\n\ndef foo():\n    return 1\n");
    s.write_json(
        "pdd-bindings.json",
        &json!({"schema_version": "pdd.bindings.v1", "modules": [
            {"module": "model-manifest.json", "stories": [], "prompt": "prompts/worker-1.prompt.md"},
            {"module": "model-manifest.json", "stories": [], "prompt": "prompts/worker-2.prompt.md"}
        ]}),
    );
    s.commit("dup owners");
    let r = s.run(&["lint", "--local", "--json"]);
    assert_eq!(r.code, 0, "{r:?}");
    let mut dup = codes_at(&r.json(), "duplicate-owner");
    dup.sort();
    assert_eq!(dup, vec!["model-manifest.json", "src/foo.py"]);
}

// test/core/lint/story-lint-scope-3642.test.mjs (Test D)
#[test]
fn lint_target_and_diff_scope_isolate_untouched_files_and_catch_delete_rename_callers() {
    let s = Sandbox::new();
    s.write(
        "prompts/helper.prompt.md",
        "# Helper\n\nProvide shared math.\n\n## Dependencies\n\nNone.\n",
    );
    s.write(
        "prompts/target.prompt.md",
        "# Target\n\nOwn `src/caller.mjs`.\n\n## Dependencies\n\n- [Helper](helper.prompt.md)\n",
    );
    s.write(
        "prompts/dep-on-target.prompt.md",
        "# Dependent\n\nUses target.\n\n## Dependencies\n\n- [Target](target.prompt.md)\n",
    );
    s.write(
        "src/caller.mjs",
        "// Prompt: prompts/target.prompt.md\nexport const call = () => 1;\n",
    );
    let clean_story = "# Clean flow\n\nAs a customer, I want a subtotal shown, so that I know the cost.\n\n## Acceptance criteria\n\n1. Showing 2 items prints \"$2.00\" and exits with code 0.\n";
    s.write("user_stories/clean.md", clean_story);
    s.write(
        "user_stories/broken.md",
        "# Broken untouched story\n\nAs a shopper, I forgot acceptance criteria.\n",
    );
    s.write(
        "src/old.mjs",
        "// Prompt: prompts/never-existed.prompt.md\nexport const old = () => 0;\n",
    );
    s.write("app-map.json", "{ \"broken\": json }\n");
    s.init("main");
    s.commit("base");

    for args in [
        &["lint", "--local", "user_stories/clean.md"][..],
        &["lint", "user_stories/clean.md"][..],
    ] {
        let r = s.run(args);
        let want_err = if args.contains(&"--local") {
            "Note: --local is deprecated; plain 'pdd lint' is offline by default.\n"
        } else {
            ""
        };
        assert_eq!((r.code, r.stderr.as_str()), (0, want_err), "{args:?} {r:?}");
        assert!(r.stdout.contains("(0 errors, 0 warnings)"), "{r:?}");
    }
    let r = s.run(&["lint", "user_stories/"]);
    assert_eq!(r.code, 0, "trailing slash: {r:?}");
    let r = s.run_in(&s.repo.join("user_stories"), &["lint", "."], &[]);
    assert_eq!(r.code, 0, "dot from subdir: {r:?}");
    let r = s.run(&["lint", "--local"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(!r.stdout.contains("[story-no-criteria]"));
    assert!(r.stderr.contains("src/old.mjs") && r.stderr.contains("[broken-prompt-header]"));
    assert!(r.stderr.contains("app-map.json") && r.stderr.contains("[invalid-json]"));

    s.write(
        "user_stories/clean.md",
        &clean_story.replace("know the cost", "know the total cost"),
    );
    s.commit("edit clean story");
    let r = s.run(&["lint", "--diff", "HEAD~1"]);
    assert_eq!((r.code, r.stderr.as_str()), (0, ""), "{r:?}");
    s.write("prompts/target.prompt.md", "# Target\n\nOwn `src/caller.mjs`. Updated wording.\n\n## Dependencies\n\n- [Helper](helper.prompt.md)\n");
    s.commit("edit target");
    let r = s.run(&["lint", "--diff", "HEAD~1"]);
    assert_eq!(
        (r.code, r.stderr.as_str()),
        (0, ""),
        "lookup index keeps unchanged deps: {r:?}"
    );

    let untouched = ["src/old.mjs", "user_stories/broken.md", "app-map.json"];
    s.git(&["rm", "-q", "prompts/target.prompt.md"]);
    s.commit("delete target");
    let r = s.run(&["lint", "--diff", "HEAD~1"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(
        r.stderr.contains("src/caller.mjs") && r.stderr.contains("[broken-prompt-header]"),
        "{r:?}"
    );
    assert!(
        r.stderr.contains("prompts/dep-on-target.prompt.md")
            && r.stderr.contains("[broken-dependency-link]"),
        "{r:?}"
    );
    for p in untouched {
        assert!(!r.stderr.contains(p), "{p}: {r:?}");
    }

    s.git(&["reset", "--hard", "-q", "HEAD~1"]);
    fs::remove_file(s.repo.join("prompts/target.prompt.md")).unwrap();
    let r = s.run(&["lint", "--diff", "HEAD"]);
    assert_eq!(r.code, 1, "unstaged delete: {r:?}");
    assert!(
        r.stderr.contains("src/caller.mjs") && !r.stderr.contains("src/old.mjs"),
        "{r:?}"
    );

    s.git(&["checkout", "--", "prompts/target.prompt.md"]);
    s.git(&[
        "mv",
        "prompts/target.prompt.md",
        "prompts/renamed-target.prompt.md",
    ]);
    s.commit("rename target");
    let r = s.run(&["lint", "--diff", "HEAD~1"]);
    assert_eq!(r.code, 1, "rename: {r:?}");
    assert!(
        r.stderr.contains("src/caller.mjs") && r.stderr.contains("[broken-prompt-header]"),
        "{r:?}"
    );
    assert!(
        r.stderr.contains("prompts/dep-on-target.prompt.md"),
        "{r:?}"
    );
    assert!(
        !r.stderr.contains("src/old.mjs") && !r.stderr.contains("user_stories/broken.md"),
        "{r:?}"
    );

    s.git(&["reset", "--hard", "-q", "HEAD~1"]);
    s.write(
        "user_stories/untracked-bad.md",
        "# New broken story\n\n```json\n{\"cut\": true\n",
    );
    let r = s.run(&["lint", "--diff", "HEAD"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(
        r.stderr.contains("user_stories/untracked-bad.md")
            && r.stderr.contains("[truncated-markdown-fence]"),
        "{r:?}"
    );
    assert!(!r.all().contains("user_stories/broken.md"), "{r:?}");
}

// test/core/lint/story-lint-scope-3642.test.mjs (Tests F, G, H)
#[test]
fn lint_targets_scenario_repo_cwd_relative_slugs_and_unmatched_words() {
    let s = Sandbox::new();
    s.write(
        "prompts/shared.prompt.md",
        "# Shared\n\nOwn `src/clean.mjs`.\n\n## Dependencies\n\nNone.\n",
    );
    s.write(
        "prompts/broken.prompt.md",
        "# Broken prompt\n\n## Dependencies\n\n- [Ghost](does-not-exist.prompt.md)\n",
    );
    s.write(
        "src/clean.mjs",
        "// Prompt: prompts/shared.prompt.md\nexport const ok = () => true;\n",
    );
    s.write(
        "src/old.mjs",
        "// Prompt: prompts/never-existed.prompt.md\nexport const old = () => false;\n",
    );
    s.write("user_stories/clean.md", "# Clean checkout\n\nAs a shopper, I want the subtotal displayed.\n\n## Acceptance criteria\n\n1. Checkout prints \"$10.00\" and exits with code 0.\n");
    s.write_json(
        "tests/clean.json",
        &scenario(
            "user_stories/clean.md",
            "prompts/shared.prompt.md",
            "checkout",
            "Checkout prints \"$10.00\" and exits with code 0.",
        ),
    );
    s.write("user_stories/sibling.md", "# Sibling\n\nAs a user, I want sibling behavior.\n\n## Acceptance criteria\n\n1. Sibling handles errors gracefully.\n");
    s.write_json(
        "tests/sibling.json",
        &scenario(
            "user_stories/sibling.md",
            "prompts/shared.prompt.md",
            "sibling",
            "Sibling handles errors gracefully.",
        ),
    );
    s.write("user_stories/no-scenario.md", "# No scenario\n\nAs an editor, I want preview text shown.\n\n## Acceptance criteria\n\n1. Preview prints \"Ready\" and exits with code 0.\n");
    s.write(
        "user_stories/broken.md",
        "# Broken story\n\nAs a shopper, I forgot acceptance criteria.\n",
    );
    // Test H: transitive prompt error, malformed paired scenario, non-runtime JSON.
    s.write(
        "prompts/dep-broken.prompt.md",
        "# Dep Broken\n\n```json\n{\"truncated\": true\n",
    );
    s.write(
        "prompts/entry.prompt.md",
        "# Entry\n\nCalls dep.\n\n## Dependencies\n\n- [Dep](dep-broken.prompt.md)\n",
    );
    s.write("user_stories/trans.md", "# Transitive chain\n\nAs a buyer, I want checkout confirmed.\n\n## Acceptance criteria\n\n1. Checkout prints \"Done\".\n");
    s.write_json(
        "tests/trans.json",
        &scenario(
            "user_stories/trans.md",
            "prompts/entry.prompt.md",
            "checkout",
            "Checkout prints \"Done\".",
        ),
    );
    s.write("user_stories/badjson.md", "# Bad json story\n\nAs a shopper, I want valid responses.\n\n## Acceptance criteria\n\n1. Checkout prints \"OK\".\n");
    s.write("tests/badjson.json", "{not valid json\n");
    s.write("tests/orphan.json", "{\"custom\": true}\n");
    s.write("tests/cases.json", "{\"cases\": []}\n");
    fs::create_dir_all(s.repo.join("sub")).unwrap();
    s.init("main");
    s.commit("fixture");

    let r = s.run(&["lint", "--local", "user_stories/clean.md", "--json"]);
    assert_eq!(r.code, 0, "{r:?}");
    let doc = r.json();
    assert_eq!(doc["problems"], json!([]));
    assert!(
        !strs(&doc["warnings"])
            .iter()
            .any(|w| w.contains("sibling") || w.contains("old.mjs") || w.contains("broken")),
        "{r:?}"
    );

    let r = s.run(&["lint", "--local", "prompts/broken.prompt.md"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(
        r.stderr.contains("prompts/broken.prompt.md")
            && r.stderr.contains("[broken-dependency-link]")
    );
    assert!(!r.stderr.contains("src/old.mjs") && !r.stderr.contains("user_stories/broken.md"));
    for target in [
        "user_stories/no-scenario.md",
        "src/clean.mjs",
        "tests/orphan.json",
        "tests/cases.json",
        "broken.prompt.md",
    ] {
        let r = s.run(&["lint", "--local", target]);
        let want = if target == "broken.prompt.md" { 1 } else { 0 };
        assert_eq!(r.code, want, "{target}: {r:?}");
    }

    let sub = s.repo.join("sub");
    let r = s.run_in(&sub, &["lint", "--local", "../user_stories/broken.md"], &[]);
    assert_eq!(r.code, 0, "{r:?}");
    assert!(!r.stdout.contains("[story-no-criteria]"), "{r:?}");
    let r = s.run_in(
        &sub,
        &["lint", "--local", "../prompts/broken.prompt.md"],
        &[],
    );
    assert_eq!(r.code, 1, "{r:?}");
    assert!(
        r.stderr.contains("prompts/broken.prompt.md")
            && r.stderr.contains("[broken-dependency-link]")
    );

    let r = s.run(&["lint", "--local", "user_stories/trans.md"]);
    assert_eq!(r.code, 1, "transitive prompt error: {r:?}");
    assert!(
        r.stderr.contains("prompts/dep-broken.prompt.md")
            && r.stderr.contains("[truncated-markdown-fence]")
    );
    let r = s.run(&["lint", "user_stories/badjson.md", "--json"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(
        strs(&r.json()["problems"])
            .iter()
            .any(|p| p.contains("tests/badjson.json") && p.contains("[invalid-json]")),
        "{r:?}"
    );

    for word in ["only-story.prompt.md", ""] {
        let r = s.run(&["lint", word]);
        assert_eq!(r.code, 2, "{word:?}: {r:?}");
    }
    let r = s.run(&["lint", "no-such-story", "--json"]);
    assert_eq!(r.code, 2, "{r:?}");
    assert_eq!(strs(&r.json()["unmatched"]), vec!["no-such-story"]);
    assert!(strs(&r.json()["problems"])[0].contains("pdd status --files"));
}

// test/core/lint/story-lint-scope-3642.test.mjs (Test G)
#[test]
fn lint_native_only_inversion_svg_reference_delete_and_rename_replacement() {
    let s = Sandbox::new();
    s.write("prompts/db.prompt.md", "---\nkind: native-only\nreason: Handles storage.\n---\n\n# DB\n\nHandles storage.\n\n## Dependencies\n\nNone.\n");
    s.write(
        "prompts/mid.prompt.md",
        "# Mid\n\nCalls db.\n\n## Dependencies\n\n- [DB](db.prompt.md)\n",
    );
    s.write("prompts/screen.ui.svg", "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"200\" height=\"100\"><text x=\"10\" y=\"20\">OK</text></svg>\n");
    s.write(
        "prompts/ref-svg.prompt.md",
        "# Ref SVG\n\n![Screen][mockup]\n\n[mockup]: screen.ui.svg\n\n## Dependencies\n\nNone.\n",
    );
    s.write(
        "prompts/target.prompt.md",
        "# Target\n\nOwn `src/caller.mjs`.\n\n## Dependencies\n\nNone.\n",
    );
    s.write(
        "src/caller.mjs",
        "// Prompt: prompts/target.prompt.md\nexport const call = () => 1;\n",
    );
    s.write("product/plan.md", "# Product Plan\n\n## Prompts\n\n- `prompts/db.prompt.md`\n- `prompts/mid.prompt.md`\n- `prompts/ref-svg.prompt.md`\n- `prompts/target.prompt.md`\n");
    s.init("main");
    s.commit("base");

    let r = s.run(&["lint", "prompts/mid.prompt.md", "--json"]);
    assert_eq!(r.code, 0, "{r:?}");
    assert!(
        strs(&r.json()["warnings"])
            .iter()
            .any(|w| w.contains("[inverted-native-only-dependency]")
                && w.contains("prompts/db.prompt.md")),
        "{r:?}"
    );

    fs::remove_file(s.repo.join("prompts/screen.ui.svg")).unwrap();
    let r = s.run(&["lint", "--diff", "HEAD", "--json"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(
        strs(&r.json()["problems"])
            .iter()
            .any(|p| p.contains("prompts/ref-svg.prompt.md")
                && p.contains("screen.ui.svg")
                && p.contains("[broken-relative-link]")),
        "{r:?}"
    );
    s.git(&["checkout", "--", "prompts/screen.ui.svg"]);

    fs::remove_file(s.repo.join("prompts/target.prompt.md")).unwrap();
    let r = s.run(&["lint", "--diff", "HEAD", "src/caller.mjs"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(r.stderr.contains("src/caller.mjs") && r.stderr.contains("[broken-prompt-header]"));
    let r = s.run(&["lint", "--diff", "nonexistent-ref-3642", "src/caller.mjs"]);
    assert_eq!(r.code, 2, "{r:?}");
    assert!(r.stderr.contains("nonexistent-ref-3642"));
    let r = s.run(&["lint", "--diff", "HEAD", "--json"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(
        has_finding(
            &r.json(),
            "product-prompt-inventory-drift",
            "product/plan.md"
        ),
        "{r:?}"
    );
    s.git(&["checkout", "--", "prompts/target.prompt.md"]);

    s.git(&["mv", "prompts/target.prompt.md", "prompts/moved.prompt.md"]);
    s.write(
        "prompts/target.prompt.md",
        "# Replaced target\n\n## Dependencies\n\n- [Ghost](never-existed.prompt.md)\n",
    );
    let r = s.run(&["lint", "--diff", "HEAD"]);
    assert_eq!(r.code, 1, "{r:?}");
    assert!(
        r.stderr.contains("prompts/target.prompt.md")
            && r.stderr.contains("[broken-dependency-link]"),
        "{r:?}"
    );
    assert!(!r.stderr.contains("[broken-prompt-header]"), "{r:?}");
}

fn ledger_repo(
    steps: usize,
    world: Value,
    extra: Option<(&str, Value)>,
    pdd_json: Option<Value>,
) -> Sandbox {
    let s = Sandbox::new();
    s.write("prompts/ledger.prompt.md", "# Ledger\n\nApply one `step({ n })` transition and return `{ ok: true }`.\n\n## Dependencies\n\nNone.\n");
    s.write("user_stories/ledger.md", "# Run ledger step\n\nAs a ledger operator, I want each step to return ok, so that balances stay consistent.\n\n## Acceptance criteria\n\n1. Calling step returns ok true.\n");
    let steps: Vec<Value> = (1..=steps)
        .map(|i| json!({"id": format!("s{i}"), "op": "step", "input": {"n": i}, "checks": {"1": [["result", "/ok", "=", true]]}}))
        .collect();
    let mut doc =
        json!({"entry_path": "prompts/ledger.prompt.md", "initial_world": world, "steps": steps});
    if let Some((k, v)) = extra {
        doc[k] = v;
    }
    s.write_json("tests/ledger.json", &doc);
    if let Some(cfg) = pdd_json {
        s.write_json("pdd.json", &cfg);
    }
    s.init("main");
    s.commit("init");
    s
}

// Oversized Story warnings now come from runtime preflight; retired lint.scenario is ignored.
#[test]
fn scenario_oversized_warns_via_runtime_preflight_and_ignores_retired_lint_scenario_config() {
    let over = ledger_repo(16, json!({"balance": 100}), None, None);
    for args in [&["lint"][..], &["lint", "--local"][..]] {
        let r = over.run(args);
        let want_err = if args.contains(&"--local") {
            "Note: --local is deprecated; plain 'pdd lint' is offline by default.\n"
        } else {
            ""
        };
        assert_eq!((r.code, r.stderr.as_str()), (0, want_err), "{r:?}");
        assert!(
            r.stdout.contains("[runtime-warning]")
                && r.stdout.contains("16 scenario steps (limit: 15)"),
            "{r:?}"
        );
    }
    let healthy = ledger_repo(15, json!({"balance": 100, "note": "small"}), None, None);
    let r = healthy.run(&["lint"]);
    assert_eq!(r.code, 0, "{r:?}");
    assert!(!r.all().contains("oversized Story"));
    assert!(
        r.stdout
            .contains("Lint OK: 1 prompt, 1 Story, 1 test (0 errors, 1 warning)"),
        "{r:?}"
    );

    // Everyday `pdd lint --diff` honors working-tree pdd.json edits (no base-trust warning).
    let fx = ledger_repo(
        12,
        json!({"balance": 100}),
        None,
        Some(json!({"lint": {"rules": {"truncated-markdown-table": "error"}}})),
    );
    fx.write_json(
        "pdd.json",
        &json!({"lint": {"rules": {"truncated-markdown-table": "warn"}}}),
    );
    let r = fx.run(&["lint", "--diff", "main"]);
    assert_eq!(r.code, 0, "{r:?}");
    assert!(!r.all().contains("[lint-config-untrusted]"));
}

// test/lint-compact-and-hints.test.mjs
#[test]
fn compact_scenario_refusal_lists_operators_and_scoped_lint_isolates_siblings() {
    let s = Sandbox::new();
    s.write(
        "prompts/shared.prompt.md",
        "# Shared\n\nReturn `{ ok: true }` from `run()`.\n\n## Dependencies\n\nNone.\n",
    );
    s.write("user_stories/clean-story.md", "# Clean\n\nAs a developer, I want clean checks.\n\n## Acceptance criteria\n\n1. Running returns ok true.\n");
    s.write_json("tests/clean-story.json", &json!({"entry_path": "prompts/shared.prompt.md", "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"1": [["result", "/ok", "=", true]]}}]}));
    s.write("user_stories/broken-story.md", "# Broken\n\nAs a developer, I want errors caught.\n\n## Acceptance criteria\n\n1. Running returns ok true.\n");
    s.write_json("tests/broken-story.json", &json!({"entry_path": "prompts/shared.prompt.md", "steps": [{"id": "s1", "op": "run", "input": {}, "checks": {"1": [["result", "/ok", "bogus_op", true]]}}]}));
    s.write("user_stories/warn-story.md", "# Warn\n\nAs a developer, I want patch-null warnings.\n\n## Acceptance criteria\n\n1. Running returns ok true.\n");
    s.write_json("tests/warn-story.json", &json!({"entry_path": "prompts/shared.prompt.md", "seeds": {"base": {"note": "hi"}}, "steps": [{"id": "s1", "op": "run", "from": "base", "patch": {"note": null}, "checks": {"1": [["result", "/ok", "=", true]]}}]}));
    s.write_json("tests/pipeline.json", &json!({"steps": ["build", "test"]}));
    s.init("main");
    s.commit("init");

    let r = s.run(&["lint", "--json"]);
    assert_eq!(r.code, 1, "{r:?}");
    let doc = r.json();
    let problem = strs(&doc["problems"])
        .into_iter()
        .find(|p| p.contains("tests/broken-story.json"))
        .expect("compile error");
    assert!(
        problem.contains("bogus_op") && problem.contains("Fix:"),
        "{problem}"
    );
    for op in [
        "==",
        "<",
        ">",
        "lt",
        "lte",
        "gt",
        "gte",
        "length_at_least",
        "length_at_most",
        "integer_relation",
        "includes_all",
    ] {
        assert!(problem.contains(op), "missing operator {op}: {problem}");
    }
    assert!(!problem.contains("skills/pdd/references/"), "{problem}");
    assert!(
        strs(&doc["warnings"])
            .iter()
            .any(|w| w.contains("tests/warn-story.json")
                && w.contains("\"patch\" sets \"note\" to null")),
        "{r:?}"
    );
    assert!(!strs(&doc["problems"])
        .iter()
        .any(|p| p.contains("pipeline.json")));

    for target in ["broken-story", "tests/broken-story.json"] {
        let r = s.run(&["lint", target, "--json"]);
        assert_eq!(r.code, 1, "{target}: {r:?}");
    }
    let r = s.run(&["lint", "clean-story", "--json"]);
    assert_eq!(r.code, 0, "{r:?}");
    assert_eq!(r.json()["problems"], json!([]));
    assert!(!strs(&r.json()["warnings"])
        .iter()
        .any(|w| w.contains("warn-story") || w.contains("broken-story")));
}

fn ai_repo() -> Sandbox {
    let s = Sandbox::new();
    s.write(
        "prompts/ok.prompt.md",
        "# Ok\n\nOwn `src/ok.mjs`. Return 1.\n\n## Dependencies\n\nNone.\n",
    );
    s.write(
        "src/ok.mjs",
        "// Prompt: prompts/ok.prompt.md\n\nexport const ok = () => 1;\n",
    );
    s.init("main");
    s.commit("init");
    s
}

fn count_files(dir: &Path) -> usize {
    fs::read_dir(dir).map(|d| d.count()).unwrap_or(0)
}

// test/ai-lint-engine.test.mjs (fail-visible, cache outside repo) + agnostic-matrix Matrix 5/6
#[test]
fn ai_lint_incomplete_runs_never_cache_and_cache_lives_outside_repo() {
    let s = ai_repo();
    let cache = s.scratch.join("ext-cache");
    let cache_s = cache.to_string_lossy().into_owned();

    s.fake_tool(
        "claude",
        "#!/bin/sh\ncat >/dev/null\necho 'garbage not json'\n",
    );
    let r = s.run_env(
        &["lint", "--ai", "--provider", "claude"],
        &[("PDD_CACHE_DIR", &cache_s)],
    );
    assert_eq!(r.code, 0, "{r:?}");
    assert!(r.stderr.contains("AI lint unavailable/incomplete"), "{r:?}");
    assert!(
        !r.stdout.contains("0 findings") && !r.stdout.contains("AI lint OK"),
        "{r:?}"
    );
    assert_eq!(
        count_files(&cache.join("lint")),
        0,
        "failed runs are never cached"
    );

    s.fake_tool("claude", "#!/bin/sh\ncat >/dev/null\necho 'Claude Code v1.2.3'\necho 'Error: authentication failed' >&2\nexit 1\n");
    let r = s.run_env(
        &["lint", "--ai", "--provider", "claude", "--json"],
        &[("PDD_CACHE_DIR", &cache_s)],
    );
    assert_eq!(r.code, 0, "{r:?}");
    let doc = r.json();
    assert_eq!(doc["ai_status"], "unavailable");
    assert!(
        doc["ai_warning"]
            .as_str()
            .unwrap_or("")
            .contains("authentication failed"),
        "{r:?}"
    );
    assert_eq!(count_files(&cache.join("lint")), 0);

    let calls = s.scratch.join("claude-calls");
    s.fake_tool(
        "claude",
        &format!(
            "#!/bin/sh\ncat >/dev/null\necho x >> '{}'\necho '{{\"findings\": []}}'\n",
            calls.display()
        ),
    );
    let n_calls = || {
        fs::read_to_string(&calls)
            .map(|t| t.lines().count())
            .unwrap_or(0)
    };
    let status_before = Command::new("git")
        .args(["status", "--porcelain", "--ignored"])
        .current_dir(&s.repo)
        .output()
        .unwrap()
        .stdout;
    let r = s.run_env(
        &[
            "lint",
            "--ai",
            "--provider",
            "claude",
            "--json",
            "prompts/ok.prompt.md",
        ],
        &[("PDD_CACHE_DIR", &cache_s)],
    );
    assert_eq!(r.code, 0, "{r:?}");
    let doc = r.json();
    assert_eq!(doc["ai_status"], "ok");
    let key = doc["cache_key"].as_str().unwrap().to_string();
    assert!(
        cache.join("lint").join(format!("{key}.json")).is_file(),
        "cache under PDD_CACHE_DIR/lint"
    );
    assert!(!s
        .home
        .join(".cache/pdd/lint")
        .join(format!("{key}.json"))
        .exists());
    assert!(!s.repo.join(".pdd").exists(), "no .pdd/ inside the repo");
    let status_after = Command::new("git")
        .args(["status", "--porcelain", "--ignored"])
        .current_dir(&s.repo)
        .output()
        .unwrap()
        .stdout;
    assert_eq!(status_after, status_before, "zero repo writes");
    assert_eq!(n_calls(), 1);
    let args = [
        "lint",
        "--ai",
        "--provider",
        "claude",
        "--json",
        "prompts/ok.prompt.md",
    ];
    let again = s.run_env(&args, &[("PDD_CACHE_DIR", &cache_s)]);
    assert_eq!(again.json()["cached"], true, "{again:?}");
    assert_eq!(
        n_calls(),
        1,
        "identical inputs hit the cache with 0 AI calls"
    );
    s.write(
        "prompts/ok.prompt.md",
        "# Ok\n\nOwn `src/ok.mjs`. Return 2.\n\n## Dependencies\n\nNone.\n",
    );
    let edited = s.run_env(&args, &[("PDD_CACHE_DIR", &cache_s)]);
    assert_eq!(edited.json()["cached"], false, "{edited:?}");
    assert_ne!(edited.json()["cache_key"], doc["cache_key"]);
    assert_eq!(n_calls(), 2, "an edit invalidates the cache");

    #[cfg(unix)]
    {
        let outside = s.scratch.join("outside-dir");
        let sym_parent = s.scratch.join("sym-cache");
        fs::create_dir_all(&outside).unwrap();
        fs::create_dir_all(&sym_parent).unwrap();
        std::os::unix::fs::symlink(&outside, sym_parent.join("lint")).unwrap();
        let r = s.run_env(
            &[
                "lint",
                "--ai",
                "--provider",
                "claude",
                "--json",
                "prompts/ok.prompt.md",
            ],
            &[("PDD_CACHE_DIR", sym_parent.to_str().unwrap())],
        );
        assert_eq!(r.code, 0, "{r:?}");
        assert_eq!(count_files(&outside), 0, "symlinked cache dir is refused");
    }

    // No AI CLI on PATH: advisory exit 0 with a friendly note.
    let r = s.run_in(&s.repo, &["lint", "--ai"], &[("PATH", "/usr/bin:/bin")]);
    assert_eq!(r.code, 0, "{r:?}");
    assert!(r.stderr.contains("No supported AI CLI provider"), "{r:?}");
    assert!(!r.stderr.contains("ENOENT"));
}

// test/ai-lint-engine.test.mjs (blind-review #2, #3) + test/cli.test.mjs (3751)
#[test]
fn ai_lint_tier0_errors_exit_1_bad_refs_exit_2_and_flag_guards() {
    let s = ai_repo();
    s.fake_tool(
        "claude",
        "#!/bin/sh\ncat >/dev/null\necho '{\"findings\": []}'\n",
    );
    s.git(&["checkout", "-q", "-b", "feat/broken"]);
    s.write(
        "prompts/broken-dep.prompt.md",
        "# Broken\n\n## Dependencies\n- [Ghost](ghost.prompt.md)\n",
    );
    for args in [
        &[
            "lint",
            "--ai",
            "--provider",
            "claude",
            "--json",
            "prompts/broken-dep.prompt.md",
        ][..],
        &[
            "lint",
            "--ai",
            "--provider",
            "claude",
            "--json",
            "--diff",
            "main",
        ][..],
    ] {
        let r = s.run(args);
        assert_eq!(r.code, 1, "{args:?}: {r:?}");
        let doc = r.json();
        assert_eq!(doc["ok"], false);
        assert!(r.stdout.contains("broken-dependency-link"), "{r:?}");
    }
    fs::remove_file(s.repo.join("prompts/broken-dep.prompt.md")).unwrap();

    for args in [
        &[
            "lint",
            "--ai",
            "--ai-emit-pack",
            "--diff",
            "--upload-pack=evil",
        ][..],
        &["lint", "--ai", "--ai-emit-pack", "--diff", "-n"][..],
        &[
            "lint",
            "--ai",
            "--ai-emit-pack",
            "--diff",
            "nonexistent-branch-ref",
        ][..],
        &[
            "lint",
            "--ai",
            "--ai-emit-pack",
            "--diff",
            "--base",
            "nonexistent-branch-ref",
        ][..],
    ] {
        let r = s.run(args);
        assert_eq!(r.code, 2, "{args:?}: {r:?}");
        assert!(
            r.stdout.is_empty() || !r.stdout.contains("pdd.ai-lint-pack.v1"),
            "{r:?}"
        );
    }

    for args in [
        &["lint", "--model", "gpt-5"][..],
        &["lint", "--local", "--model", "gpt-5"][..],
        &["lint", "--remote", "--model", "gpt-5"][..],
        &["lint", "--agent", "claude"][..],
        &["lint", "--ai", "--provider", "claude", "--agent", "claude"][..],
        &["lint", "--ai", "--provider", "not-a-real-cli"][..],
    ] {
        let r = s.run(args);
        assert_eq!(r.code, 2, "{args:?}: {r:?}");
        assert_eq!(r.stdout, "", "{args:?}");
    }
    let r = s.run(&["lint", "--model", "gpt-5"]);
    assert!(r.stderr.contains("--ai"), "{r:?}");
    let r = s.run(&[
        "lint",
        "--ai",
        "--agent",
        "claude",
        "--json",
        "prompts/ok.prompt.md",
    ]);
    assert_eq!(r.code, 0, "named launcher: {r:?}");
    assert_eq!(r.json()["provider"], "claude");
}

// test/plain-prompts-and-frontmatter.test.mjs + test/cli.test.mjs (3537)
#[test]
fn removed_interface_draft_fill_hash_compact_and_approve_exit_2() {
    let harbor = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../test/fixtures/harbor");
    let place = "prompts/place_order.prompt.md";
    let s = Sandbox::new();
    for rel in [
        place,
        "user_stories/place-order.md",
        "tests/place-order.json",
    ] {
        s.write(rel, &fs::read_to_string(harbor.join(rel)).unwrap());
    }
    s.init("main");
    s.commit("init");
    for argv in [
        &["interface", "draft"][..],
        &["interface", "draft", place][..],
        &["test", "--fill-hash"][..],
        &["test", "--compact"][..],
        &["approve", place][..],
        &["approve", place, "--automatic"][..],
        &["approve", place, "--tests"][..],
    ] {
        let r = s.run(argv);
        assert_eq!(r.code, 2, "{argv:?}: {r:?}");
        assert_eq!(r.stdout, "", "{argv:?}");
    }
}

#[test]
fn lint_checks_authored_companions_and_story_coverage() {
    const PART1: &str = "tests/checkout.part1.json";
    const PART2: &str = "tests/checkout.part2.json";
    let s = Sandbox::new();
    s.init("main");
    s.write(
        "user_stories/checkout.md",
        "# Checkout\n\nAs a shopper, I want an order receipt.\n\n## Acceptance criteria\n\n1. Checkout accepts the order.\n2. Checkout returns the total.\n",
    );
    s.write(
        "prompts/checkout.prompt.md",
        "# Checkout\n\nReturn the receipt.\n",
    );
    s.commit("Add checkout Story");
    s.git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);

    let mut first = json!({
        "entry_path": "prompts/checkout.prompt.md",
        "criteria_scope": ["AC1"],
        "steps": [{"id": "accept", "op": "run", "input": {},
                   "checks": {"1": [["result", "/accepted", "=", true]]}}]
    });
    let second = json!({
        "entry_path": "prompts/checkout.prompt.md",
        "criteria_scope": ["AC2"],
        "steps": [{"id": "total", "op": "run", "input": {},
                   "checks": {"2": [["result", "/total", "=", 12]]}}]
    });
    s.write_json(PART1, &first);
    s.write_json(PART2, &second);
    for args in [
        vec!["lint"],
        vec!["lint", PART1],
        vec!["lint", PART1, PART2],
        vec!["lint", "--diff", "origin/main"],
    ] {
        let result = s.run(&args);
        assert_eq!(result.code, 0, "{args:?}: {result:?}");
    }

    s.commit("Add checkout companion scenarios");
    s.git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);
    fs::remove_file(s.repo.join(PART2)).unwrap();
    for args in [vec!["lint"], vec!["lint", "--diff", "origin/main"]] {
        let result = s.run(&args);
        assert_eq!(result.code, 1, "{args:?}: {result:?}");
        assert!(result.all().contains("[unchecked-criteria]"), "{result:?}");
        assert!(result.all().contains("AC2"), "{result:?}");
    }
    let result = s.run(&["lint", PART1]);
    assert_eq!(result.code, 0, "{result:?}");

    for (scope, diagnostic) in [
        (json!([]), "criteria_scope"),
        (json!(null), "criteria_scope"),
        (json!([1]), "criteria_scope"),
        (json!(["AC1", "1"]), "criteria_scope"),
        (json!(["AC9"]), "AC9"),
        (json!(["AC2"]), "exact check"),
    ] {
        first["criteria_scope"] = scope;
        s.write_json(PART1, &first);
        let result = s.run(&["lint", PART1]);
        assert_eq!(result.code, 1, "{first}: {result:?}");
        assert!(result.all().contains(diagnostic), "{first}: {result:?}");
    }

    first.as_object_mut().unwrap().remove("criteria_scope");
    s.write_json(PART1, &first);
    let result = s.run(&["lint", PART1]);
    assert_eq!(result.code, 1, "{result:?}");
    assert!(result.all().contains("[unchecked-criteria]"), "{result:?}");
    assert!(result.all().contains("AC2"), "{result:?}");
}

#[test]
fn cli_lint_diff_warns_on_legacy_prompt_files_in_human_and_json_modes() {
    let s = Sandbox::new();
    s.init("main");
    s.write("prompts/legacy.prompt", "Legacy v1\n");
    s.write(
        "prompts/modern.prompt.md",
        "# Modern\n\nOwn `src/modern.mjs`.\n\n## Dependencies\nNone.\n",
    );
    s.write("src/other.mjs", "export const v = 1;\n");
    s.commit("init");
    s.git(&["checkout", "-q", "-b", "feat"]);

    s.write("prompts/legacy.prompt", "Legacy v2\n");
    let human = s.run(&["lint", "--diff", "main"]);
    assert_eq!(human.code, 0, "{human:?}");
    assert!(
        human.stdout.contains("[diff-legacy-prompt]")
            && human.stdout.contains("prompts/legacy.prompt")
            && human.stdout.contains(".prompt.md"),
        "{human:?}"
    );
    assert!(human.stdout.contains("1 warning"), "{human:?}");

    let json_res = s.run(&["lint", "--diff", "main", "--json"]);
    assert_eq!(json_res.code, 0, "{json_res:?}");
    let doc = json_res.json();
    assert_eq!(doc["ok"], true);
    assert!(has_finding(
        &doc,
        "diff-legacy-prompt",
        "prompts/legacy.prompt"
    ));
    assert!(strs(&doc["warnings"])
        .iter()
        .any(|w| w.contains("[diff-legacy-prompt]") && w.contains("prompts/legacy.prompt")));

    // Removing the legacy edit and modifying only modern.prompt.md + src/other.mjs stays quiet.
    s.git(&["checkout", "--", "prompts/legacy.prompt"]);
    s.write(
        "prompts/modern.prompt.md",
        "# Modern\n\nOwn `src/modern.mjs`. Updated.\n\n## Dependencies\nNone.\n",
    );
    s.write("src/other.mjs", "export const v = 2;\n");
    let clean = s.run(&["lint", "--diff", "main", "--json"]);
    assert_eq!(clean.code, 0, "{clean:?}");
    assert!(
        codes_at(&clean.json(), "diff-legacy-prompt").is_empty(),
        "{clean:?}"
    );
}
