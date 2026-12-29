//! Ports of the JS help and command-catalog tests to the real Rust `pdd` binary:
//! `help-teaches-pdd` vectors, grouped root and family help, `-help` routing, unknown
//! command names, the `pdd test` call budget, version flag misuse, removed-command pointers,
//! "needs a Git repository" errors, the `pdd prove` base hint and grouped `--target code`
//! skip reasons.

use pdd_cli::catalog::{public_command_routes, OptionKind};
use pdd_cli::{parse_argv, run_cli, OptionValue, RunCliOptions};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::{tempdir, TempDir};

struct Out {
    code: i32,
    stdout: String,
    stderr: String,
}

/// An isolated HOME and a non-Git working folder for each run.
struct Sandbox {
    home: TempDir,
    cwd: TempDir,
}

fn sandbox() -> Sandbox {
    Sandbox {
        home: tempdir().unwrap(),
        cwd: tempdir().unwrap(),
    }
}

fn pdd_in(cwd: &Path, home: &Path, args: &[&str]) -> Out {
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(cwd)
        .env("HOME", home)
        .env("PDD_STATE_DIR", home.join("state"))
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_RUNTIME_URL", "http://127.0.0.1:9")
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .output()
        .unwrap();
    Out {
        code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

fn pdd(sb: &Sandbox, args: &[&str]) -> Out {
    pdd_in(sb.cwd.path(), sb.home.path(), args)
}

fn argv(words: &[&str]) -> Vec<String> {
    words.iter().map(|w| (*w).to_string()).collect()
}

fn js_fixture(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../test")
        .join(rel)
}

fn assert_lines_fit(label: &str, text: &str, max: usize) {
    for line in text.lines() {
        assert!(
            line.chars().count() <= max,
            "{label}: line over {max} columns: {line:?}"
        );
    }
}

/// `test/help-teaches-pdd.vectors.test.mjs`: replay the approved Story vectors
/// (`test/runtime/help-teaches-pdd.json`) on the real binary. The JS CLI always knew its
/// package skill folder; the Rust CLI names the guide only when the /pdd skill is
/// installed, so each run gets a HOME with the installed skill.
#[test]
fn help_teaches_pdd_vectors_replay_on_the_binary() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let raw = fs::read_to_string(js_fixture("runtime/help-teaches-pdd.json")).unwrap();
    let story = fs::read_to_string(repo_root.join("user_stories/help-teaches-pdd.md")).unwrap();
    let raw_doc: Value = serde_json::from_str(&raw).unwrap();
    let compiled = pdd_core::scenario::compile_scenario(
        &raw_doc,
        "test/runtime/help-teaches-pdd.json",
        Some("user_stories/help-teaches-pdd.md"),
        Some(&story),
    );
    assert!(
        compiled.refusal().is_none(),
        "compile_scenario refused: {:?}",
        compiled.refusal()
    );
    let scenario = compiled.doc();
    let steps = scenario["steps"].as_array().unwrap();
    assert!(steps.len() >= 6);
    let mut checked = 0;
    for step in steps {
        let id = step["step_id"].as_str().unwrap();
        assert_eq!(step["operation"], "runPdd", "{id}");
        let words: Vec<&str> = step["input"]["argv"]
            .as_array()
            .unwrap()
            .iter()
            .map(|w| w.as_str().unwrap())
            .collect();
        let sb = sandbox();
        let skill = sb.home.path().join(".agents/skills/pdd");
        fs::create_dir_all(skill.join("references")).unwrap();
        fs::write(skill.join("SKILL.md"), "# pdd\n").unwrap();
        fs::write(skill.join("references/prompting.md"), "# guide\n").unwrap();
        let out = pdd(&sb, &words);
        let result = serde_json::json!({
            "exit_code": out.code,
            "stdout": out.stdout,
            "stderr": out.stderr,
        });
        for check in step["checks"].as_array().unwrap() {
            assert_eq!(check["target"], "result", "{id}");
            let path = check["path"].as_str().unwrap();
            let actual = result.pointer(path).unwrap();
            let want = &check["value"];
            let label = format!("{id} {path} {} {want}: {actual}", check["op"]);
            match check["op"].as_str().unwrap() {
                "equals" => assert_eq!(actual, want, "{label}"),
                "contains" => assert!(
                    actual.as_str().unwrap().contains(want.as_str().unwrap()),
                    "{label}"
                ),
                "not_contains" => assert!(
                    !actual.as_str().unwrap().contains(want.as_str().unwrap()),
                    "{label}"
                ),
                other => panic!("unmapped op {other} in {id}"),
            }
            checked += 1;
        }
    }
    assert!(checked >= 40, "only {checked} checks replayed");
}

/// `test/grouped-help.test.mjs` (3496): root help is the same for every alias, grouped in
/// human-first order, short, and 80-column wrapped; `pdd help all` adds the plumbing tools.
#[test]
fn root_help_is_grouped_short_wrapped_and_identical_for_every_alias() {
    let sb = sandbox();
    let base = pdd(&sb, &[]);
    assert_eq!(base.code, 0);
    for alias in [
        &["--help"][..],
        &["-h"],
        &["-help"],
        &["help"],
        &["help", "--help"],
        &["help", "-h"],
    ] {
        let out = pdd(&sb, alias);
        assert_eq!(out.code, 0, "{alias:?}");
        assert_eq!(out.stderr, "", "{alias:?}");
        assert_eq!(out.stdout, base.stdout, "{alias:?} differs from bare pdd");
    }
    let help = &base.stdout;
    assert!(!help.contains('\x1b'));
    assert!(help.len() < 4500, "root help is {} bytes", help.len());
    assert!(help.lines().count() <= 55, "root help is too long");
    assert_lines_fit("root help", help, 80);
    assert!(help.starts_with("PDD: prompt-driven development"));
    assert!(help.contains("Usage: pdd <PROMPT.md|STORY|.>"));

    // Groups and the Quick start steps keep their order.
    let order = |text: &str, needles: &[&str]| {
        let mut prev = 0;
        for needle in needles {
            let pos = text[prev..]
                .find(needle)
                .unwrap_or_else(|| panic!("{needle:?} missing or out of order"));
            prev += pos + needle.len();
        }
    };
    order(
        help,
        &[
            "Quick start:",
            "1. pdd setup",
            "2. pdd doctor",
            "3. pdd init",
            "4. /pdd <task>",
            "Core PDD workflow:",
            "  pdd status [--files|--changed]",
            "  pdd owner <file...>",
            "  pdd lint [TARGET...] [--diff]",
            "  pdd lint --ai [--diff]",
            "  pdd test [STORY...]",
            "  pdd <PROMPT.md|STORY|.>",
            "  pdd prove [--base REF]",
            "  pdd vector export [INPUT]",
            "  pdd update",
            "Autopilot (pdd autopilot --help):",
            "  pdd autopilot [--json]",
            "Cloud accounts (pdd accounts --help):",
            "  pdd codex [ARGS...]",
            "  pdd claude [ARGS...]",
            "  pdd agy [ARGS...]",
            "Help:",
            "  pdd --version",
            "  pdd help all",
            "Run pdd <command> --help",
        ],
    );
    let lower = help.to_lowercase();
    for word in [
        "pdd run",
        "simulat",
        "pdd sim ",
        "approve",
        "pdd graph",
        "pdd mcp",
        "pdd jobs",
        "pdd product",
        "pdd try",
        "private prompt interpreter",
        "share|auto",
    ] {
        assert!(!lower.contains(word), "root help mentions {word:?}");
    }
    assert!(!help.contains("skills/pdd/SKILL.md"));

    let all = pdd(&sb, &["help", "all"]);
    assert_eq!((all.code, all.stderr.as_str()), (0, ""));
    assert_eq!(all.stdout, pdd(&sb, &["--help", "--all"]).stdout);
    assert_lines_fit("pdd help all", &all.stdout, 80);
    for hidden in [
        "pdd vector export",
        "pdd mcp",
        "pdd jobs",
        "pdd completion bash|zsh",
        "pdd -VV",
    ] {
        assert!(all.stdout.contains(hidden), "pdd help all lacks {hidden}");
    }
    for route in public_command_routes() {
        let Some(word) = route.prefix.first() else {
            continue;
        };
        if *word == "help" {
            continue;
        }
        let needle = if word.starts_with('-') {
            (*word).to_string()
        } else {
            format!("pdd {word}")
        };
        assert!(all.stdout.contains(&needle), "pdd help all lacks {needle}");
    }
}

/// `test/grouped-help.test.mjs` (3496): every family help fits 80 columns, `--help --all`
/// lists every catalog form, and the everyday pages stay short.
#[test]
fn family_help_fits_80_columns_and_lists_every_catalog_form() {
    let sb = sandbox();
    let unwrap = |text: &str| text.replace("|\n      ", "|").replace("\n      ", " ");
    for family in [
        "status",
        "owner",
        "test",
        "lint",
        "prove",
        ".",
        "setup",
        "init",
        "doctor",
        "update",
        "install",
        "mcp",
        "jobs",
        "accounts",
        "autopilot",
        "metrics",
    ] {
        for tail in [&["--help"][..], &["--help", "--all"]] {
            let mut words = vec![family];
            words.extend_from_slice(tail);
            let out = pdd(&sb, &words);
            assert_eq!(out.code, 0, "{words:?}");
            assert_eq!(out.stderr, "", "{words:?}");
            assert_lines_fit(&format!("{words:?}"), &out.stdout, 80);
            let lower = out.stdout.to_lowercase();
            assert!(!lower.contains("simulat"), "{words:?}");
            assert!(!lower.contains("private prompt interpreter"), "{words:?}");
            assert!(!out.stdout.contains("Try "), "{words:?}: {}", out.stdout);
        }
        let full = unwrap(&pdd(&sb, &[family, "--help", "--all"]).stdout);
        let forms: Vec<&str> = public_command_routes()
            .iter()
            .filter(|r| {
                if family == "." {
                    r.id == "try"
                } else {
                    r.prefix.first() == Some(&family)
                }
            })
            .flat_map(|r| r.forms.iter().map(|f| f.form))
            .collect();
        assert!(!forms.is_empty(), "no catalog forms for {family}");
        for form in forms {
            assert!(
                full.contains(&format!("  {form}\n")),
                "{family} --help --all lacks {form}"
            );
        }
    }

    let test_help = pdd(&sb, &["test", "--help"]).stdout;
    assert!(test_help.lines().count() <= 30);
    assert_lines_fit("pdd test --help", &test_help, 79);
    assert!(test_help.contains("pdd test --help --all"));
    for (code, state) in [("3", "unknown"), ("4", "refused"), ("5", "not run")] {
        let row = test_help
            .lines()
            .find(|l| l.trim_start().starts_with(&format!("{code} ")))
            .unwrap_or_else(|| panic!("no exit {code} row"));
        assert!(row.to_lowercase().contains(state), "{row}");
    }
    let dot_help = pdd(&sb, &[".", "--help"]).stdout;
    assert!(dot_help.lines().count() <= 22);
    assert_lines_fit("pdd . --help", &dot_help, 79);
    assert!(dot_help.contains("--no-wait"), "{dot_help}");
    assert!(dot_help.contains("--interactive"), "{dot_help}");
    for (word, unknown_args) in [
        ("run", &["run"][..]),
        ("run", &["run", "--help"]),
        ("run", &["run", "prompts/inbox.prompt.md"]),
        ("check", &["check"]),
        ("check", &["check", "--lint"]),
        ("try", &["try"]),
        ("sim", &["sim"]),
        ("simulate", &["simulate"]),
    ] {
        let out = pdd(&sb, unknown_args);
        assert_eq!(out.code, 2, "{unknown_args:?}");
        assert_eq!(out.stdout, "", "{unknown_args:?}");
        assert_eq!(
            out.stderr,
            format!("Unknown command \"{word}\". Run pdd --help to see the commands.\n"),
            "{unknown_args:?}"
        );
        assert!(!out.stderr.contains("was removed"), "{unknown_args:?}");
    }
    let help_foobar = pdd(&sb, &["help", "foobar"]);
    for word in ["run", "check", "try", "sim", "simulate"] {
        let help_word = pdd(&sb, &["help", word]);
        assert_eq!(help_word.code, 2, "help {word}");
        assert_eq!(help_word.stdout, "", "help {word}");
        assert_eq!(
            help_word.stderr,
            format!("Unknown help command \"{word}\". Run pdd --help to see the commands.\n"),
            "help {word}"
        );
        assert!(!help_word.stderr.contains("was removed"), "help {word}");
        assert_eq!(
            help_word
                .stderr
                .replace(&format!("\"{word}\""), "\"foobar\""),
            help_foobar.stderr
        );
    }
    let setup_help = pdd(&sb, &["setup", "--help"]).stdout;
    assert_lines_fit("pdd setup --help", &setup_help, 79);
    assert!(setup_help.contains("--skills-dir PATH"));
    assert!(setup_help.contains("--skip-repo"));
    assert!(setup_help.contains("non-interactive"));
    assert!(!setup_help.contains("--update"));
    // The step list follows the real order, including installs of tools and agents.
    let step_at = |needle: &str| {
        setup_help
            .find(needle)
            .unwrap_or_else(|| panic!("setup help lacks {needle:?}:\n{setup_help}"))
    };
    let order = [
        "1. Prerequisites",
        "2. Prompt Interpreter access",
        "3. Coding agents",
        "4. PDD Cloud accounts",
        "5. /pdd and /autopilot skills",
        "6. Next",
    ];
    assert!(order.windows(2).all(|w| step_at(w[0]) < step_at(w[1])));
    assert!(setup_help.contains("install missing ones"));
    assert!(setup_help.contains("--agent LIST") && setup_help.contains("--prompt-space"));
    assert!(setup_help.contains("Setup incomplete: N steps left."));
    let autopilot_help = pdd(&sb, &["autopilot", "--help"]).stdout;
    for needle in [
        "pdd autopilot [--json]",
        "/autopilot",
        "$autopilot",
        "pdd setup",
        "pdd install herdr",
        "pdd metrics",
    ] {
        assert!(
            autopilot_help.contains(needle),
            "autopilot help lacks {needle}"
        );
    }
    assert!(!autopilot_help.contains("--engine"));

    let removed_product = pdd(&sb, &["product"]);
    assert_eq!(removed_product.code, 2);
    assert!(removed_product.stderr.contains("pdd product was removed"));
}

/// `test/grouped-help.test.mjs`: `pdd mcp` refuses an interactive terminal with exit 2.
#[test]
fn mcp_refuses_an_interactive_terminal() {
    let tmp = tempdir().unwrap();
    let env = BTreeMap::from([("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string())]);
    let opts = RunCliOptions {
        cwd: tmp.path(),
        env: &env,
        package_root: None,
        current_bin: None,
        stdin_is_tty: true,
        stdout_is_tty: true,
        stderr_is_tty: false,
    };
    assert_eq!(run_cli(&argv(&["mcp"]), &opts), 2);
}

/// `test/cli-help-words.test.mjs`: `-help` works like `--help` after a command word, and an
/// unknown command is named (without terminal control bytes) in the error.
#[test]
fn single_dash_help_routes_and_unknown_command_names_are_clean() {
    let sb = sandbox();
    for family in ["autopilot", "accounts"] {
        let short = pdd(&sb, &[family, "-help"]);
        assert_eq!(short.code, 0, "{family} -help");
        assert_eq!(short.stdout, pdd(&sb, &[family, "--help"]).stdout);
        assert!(short.stdout.contains(&format!("pdd {family}")));
    }
    for (word, shown) in [("deploy", "\"deploy\""), ("se\x1btup", "\"se tup\"")] {
        let out = pdd(&sb, &[word]);
        assert_eq!(out.code, 2, "{word:?}");
        assert_eq!(out.stdout, "");
        assert!(out.stderr.contains("Unknown command"), "{}", out.stderr);
        assert!(out.stderr.contains(shown), "{}", out.stderr);
        assert!(out.stderr.contains("pdd --help"), "{}", out.stderr);
        assert!(!out.stderr.contains('\x1b'));
    }
}

/// `test/command-catalog.test.mjs`: `pdd test --max-total-calls` (1..999999) and
/// `--no-restart-replacement` parse and show in help; `setup --skills-dir --update`,
/// `status --changed`, direct prompt runs and `--stop` parse; `run`/`check`/`try`/`sim`/`simulate`
/// are standard unknown commands.
#[test]
fn test_call_budget_setup_status_and_direct_run_parse() {
    let route = public_command_routes()
        .iter()
        .find(|r| r.id == "check")
        .unwrap();
    let budget = route
        .options
        .iter()
        .find(|o| o.name == "--max-total-calls")
        .unwrap();
    assert_eq!(
        budget.kind,
        OptionKind::Integer {
            min: 1,
            max: 999999
        }
    );
    assert!(route
        .options
        .iter()
        .any(|o| o.name == "--no-restart-replacement" && o.kind == OptionKind::Flag));
    assert!(route
        .options
        .iter()
        .any(|o| o.name == "--single-request" && o.kind == OptionKind::Flag));

    let plan = parse_argv(
        &argv(&[
            "test",
            "--journeys",
            "checkout",
            "--max-total-calls",
            "40",
            "--no-restart-replacement",
            "--single-request",
            "--no-open",
        ]),
        |_| None,
    )
    .unwrap();
    assert_eq!(plan.local, "runtime-check");
    assert_eq!(plan.options.get("--no-open"), Some(&OptionValue::Flag));
    assert_eq!(plan.operands, ["checkout"]);
    assert_eq!(
        plan.options
            .get("--max-total-calls")
            .and_then(|v| v.as_str()),
        Some("40")
    );
    assert_eq!(
        plan.options.get("--no-restart-replacement"),
        Some(&OptionValue::Flag)
    );
    assert_eq!(
        plan.options.get("--single-request"),
        Some(&OptionValue::Flag)
    );
    for ok in ["1", "999999"] {
        assert!(parse_argv(&argv(&["test", "--max-total-calls", ok]), |_| None).is_ok());
    }
    let sb = sandbox();
    for bad in ["0", "1000000", "abc"] {
        let out = pdd(&sb, &["test", "--max-total-calls", bad]);
        assert_eq!(out.code, 2, "--max-total-calls {bad}");
        assert_eq!(out.stdout, "");
    }
    let all = pdd(&sb, &["test", "--help", "--all"]).stdout;
    assert!(pdd(&sb, &["test", "--help"]).stdout.contains("--no-open"));
    assert_eq!(pdd(&sb, &["test", "--single-request", "--help"]).code, 0);
    assert_eq!(
        pdd(&sb, &["test", "--no-restart-replacement", "--help"]).code,
        0
    );
    for needle in [
        "--max-total-calls N",
        "--no-restart-replacement",
        "--single-request",
        "--no-open",
        "1..999999",
    ] {
        assert!(all.contains(needle), "test --help --all lacks {needle}");
    }

    let setup = parse_argv(
        &argv(&["setup", "--yes", "--skills-dir", "/tmp/skills", "--update"]),
        |_| None,
    )
    .unwrap();
    assert_eq!(setup.local, "setup");
    assert_eq!(
        setup.options.get("--skills-dir").and_then(|v| v.as_str()),
        Some("/tmp/skills")
    );
    assert!(setup.options.contains_key("--update") && setup.options.contains_key("--yes"));
    let status = parse_argv(
        &argv(&["status", "src/a.mjs", "--changed", "--json"]),
        |_| None,
    )
    .unwrap();
    assert_eq!(
        (status.local.as_str(), status.operands.clone()),
        ("status", vec!["src/a.mjs".to_string()])
    );
    assert!(status.options.contains_key("--changed") && status.options.contains_key("--json"));
    let init = parse_argv(&argv(&["init"]), |_| None).unwrap();
    assert_eq!(init.local, "init");
    for (words, operands, stop) in [
        (
            &["prompts/app.prompt.md"][..],
            &["prompts/app.prompt.md"][..],
            false,
        ),
        (
            &["prompts/app.prompt.md", "arg1"][..],
            &["prompts/app.prompt.md", "arg1"][..],
            false,
        ),
        (&["."][..], &[][..], false),
        (&["--page", "my-story"][..], &["my-story"][..], false),
        (&["--stop", "my-story"], &["my-story"], true),
    ] {
        let plan = parse_argv(&argv(words), |_| None).unwrap();
        assert_eq!(plan.local, "runtime-try", "{words:?}");
        assert_eq!(plan.operands, operands, "{words:?}");
        assert_eq!(plan.options.contains_key("--stop"), stop, "{words:?}");
    }
    let bad_direct = parse_argv(&argv(&[".", "--bogus"]), |_| None).unwrap_err();
    assert_eq!(bad_direct.exit_code, 2);
    assert!(
        bad_direct.message.contains("pdd --help"),
        "{}",
        bad_direct.message
    );
    for unknown in ["run", "check", "try", "sim", "simulate"] {
        let err = parse_argv(&argv(&[unknown, "my-story"]), |_| None).unwrap_err();
        assert_eq!(err.exit_code, 2, "{unknown}");
        assert_eq!(
            err.message,
            format!("Unknown command \"{unknown}\". Run pdd --help to see the commands."),
            "{unknown}"
        );
        assert!(!err.message.contains("was removed"), "{unknown}");
    }
}

/// `test/interpreter-build.vectors.test.mjs`: misused version flags exit 2 with one usage
/// line and print no version.
#[test]
fn version_flag_misuse_exits_2_without_output() {
    let sb = sandbox();
    for bad in [
        &["-VVV"][..],
        &["-VV", "extra"],
        &["-V", "-V"],
        &["--version", "--verbose"],
        &["--version", "-VV"],
    ] {
        let out = pdd(&sb, bad);
        assert_eq!(out.code, 2, "{bad:?}");
        assert_eq!(out.stdout, "", "{bad:?}");
        assert!(out.stderr.contains("pdd --help"), "{bad:?}: {}", out.stderr);
        assert_eq!(out.stderr.lines().count(), 1, "{bad:?}");
    }
}

/// `test/migration-0.2.0.test.mjs`: `pdd workflow ...` names /pdd, `pdd prove` and
/// `pdd autopilot` instead of "Unknown command".
#[test]
fn removed_workflow_command_points_to_pdd_prove_and_autopilot() {
    let sb = sandbox();
    for words in [&["workflow", "status"][..], &["workflow"]] {
        let out = pdd(&sb, words);
        assert_eq!(out.code, 2, "{words:?}");
        assert_eq!(out.stdout, "");
        for needle in [
            "pdd workflow was removed",
            "/pdd",
            "pdd prove",
            "pdd autopilot",
        ] {
            assert!(out.stderr.contains(needle), "{words:?}: {}", out.stderr);
        }
        assert!(!out.stderr.contains("Unknown command"));
    }
}

fn git(dir: &Path, args: &[&str]) {
    let ok = Command::new("git")
        .args(args)
        .current_dir(dir)
        .env("GIT_AUTHOR_NAME", "Test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .status()
        .unwrap()
        .success();
    assert!(ok, "git {args:?}");
}

/// `test/cli-ux-polish.test.mjs`: `pdd prove`, `pdd test --target code` and
/// `pdd test --blind-build` exit 2 outside Git with the same Fix line; `pdd prove` with no
/// base branch prints the `--base` Fix hint.
#[test]
fn git_required_errors_and_prove_base_hint() {
    let sb = sandbox();
    for (words, name) in [
        (&["prove"][..], "pdd prove"),
        (&["test", "--target", "code"], "pdd test --target code"),
        (&["test", "--blind-build"], "pdd test --blind-build"),
    ] {
        let out = pdd(&sb, words);
        assert_eq!(out.code, 2, "{words:?}");
        assert_eq!(out.stdout, "");
        assert!(
            out.stderr
                .starts_with(&format!("{name} needs a Git repository.")),
            "{words:?}: {}",
            out.stderr
        );
        assert!(out.stderr.contains("git init"), "{}", out.stderr);
    }

    let repo = tempdir().unwrap();
    git(repo.path(), &["init", "-q", "-b", "feature-only"]);
    fs::write(repo.path().join("README.md"), "# Demo\n").unwrap();
    git(repo.path(), &["add", "."]);
    git(repo.path(), &["commit", "-q", "-m", "init"]);
    let out = pdd_in(repo.path(), sb.home.path(), &["prove"]);
    assert_eq!(out.code, 3, "{}{}", out.stdout, out.stderr);
    assert!(
        out.stdout
            .contains("Fix: pdd prove --base <branch> (for example: pdd prove --base HEAD~1)"),
        "{}",
        out.stdout
    );
}

/// `test/cli-ux-polish.test.mjs`: `pdd test --target code` passes in a repo with no commits
/// (with a calm note), and repeated identical skip reasons collapse into one line with a
/// hint and exit 5.
#[test]
fn target_code_notes_no_commits_and_groups_repeated_skip_reasons() {
    let sb = sandbox();
    let repo = tempdir().unwrap();
    let root = repo.path();
    git(root, &["init", "-q", "-b", "main"]);
    for dir in ["prompts", "user_stories", "tests"] {
        fs::create_dir_all(root.join(dir)).unwrap();
    }
    fs::write(root.join("prompts/app.prompt.md"), "# App\n\nPrints ok.\n").unwrap();
    fs::write(
        root.join("user_stories/demo.md"),
        "# Demo\n\n## Acceptance criteria\n\n1. Prints ok.\n",
    )
    .unwrap();
    let scenario = |steps: usize| {
        let steps: Vec<Value> = (1..=steps)
            .map(|n| {
                serde_json::json!({
                    "step_id": format!("s{n}"),
                    "entry_path": "prompts/app.prompt.md",
                    "operation": "main",
                    "input": { "argv": [] },
                    "checks": [{ "criterion_id": "AC1", "target": "result", "path": "/stdout", "op": "equals", "value": "ok\n" }]
                })
            })
            .collect();
        serde_json::json!({
            "schema_version": "prompt-runtime.program-scenario.v1",
            "story_path": "user_stories/demo.md",
            "criteria": [{ "id": "AC1", "text": "Prints ok." }],
            "initial_world": {}, "simulation": {}, "context": [],
            "steps": steps,
        })
        .to_string()
    };

    fs::write(
        root.join("pdd.json"),
        r#"{"code":{"commands":{"prompts/app.prompt.md":"echo ok"}}}"#,
    )
    .unwrap();
    fs::write(root.join("tests/demo.json"), scenario(1)).unwrap();
    let pass = pdd_in(root, sb.home.path(), &["test", "--target", "code", "demo"]);
    assert_eq!(pass.code, 0, "{}{}", pass.stdout, pass.stderr);
    assert!(pass.stdout.starts_with("PASSED"), "{}", pass.stdout);
    assert!(pass.stdout.contains("no commits"), "{}", pass.stdout);
    assert!(pass.stderr.to_lowercase().contains("no commits yet"));

    fs::write(root.join("pdd.json"), r#"{"code":{"commands":{}}}"#).unwrap();
    fs::write(root.join("tests/demo.json"), scenario(3)).unwrap();
    let skip = pdd_in(root, sb.home.path(), &["test", "--target", "code", "demo"]);
    assert_eq!(skip.code, 5, "{}{}", skip.stdout, skip.stderr);
    assert_eq!(
        skip.stdout.matches("not run:").count(),
        1,
        "{}",
        skip.stdout
    );
    assert!(skip.stdout.contains("3 steps not run:"), "{}", skip.stdout);
    assert!(skip
        .stdout
        .contains("Hint: --target code is for stateless CLI prompts"));
}

/// `test/metrics.test.mjs`: the trusted `origin/main:WORKFLOW.md` `metrics:` block sets the
/// `pdd metrics` window over machine.json, and `pdd autopilot --json` remains offline & clean.
#[test]
fn workflow_metrics_block_sets_metrics_window_over_machine_json() {
    let sb = sandbox();
    let repo = tempdir().unwrap();
    let root = repo.path();
    git(root, &["init", "-q", "-b", "main"]);
    git(
        root,
        &[
            "remote",
            "add",
            "origin",
            "https://github.com/acme/my-service.git",
        ],
    );
    let template_path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../skills/autopilot/templates/WORKFLOW.md");
    let block = "metrics:\n  timezone: America/New_York\n  day_start: \"08:30\"\n  window: 48h\n  by: day\n  scope: autopilot\n";
    let base_wf = fs::read_to_string(&template_path).unwrap();
    let wf = base_wf.replace(
        "metrics:\n  timezone: UTC\n  day_start: \"00:00\"\n  days: 7\n",
        block,
    );
    let publish = |text: &str| {
        fs::write(root.join("WORKFLOW.md"), text).unwrap();
        git(root, &["add", "."]);
        git(root, &["commit", "-q", "-m", "workflow"]);
        git(root, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
    };
    publish(&wf);
    let machine = sb.home.path().join("machine.json");
    fs::write(
        &machine,
        r#"{"metrics":{"timezone":"America/Los_Angeles","day_start":"09:00","weeks":3,"by":"week","scope":"all"}}"#,
    )
    .unwrap();
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(root)
            .env("HOME", sb.home.path())
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env("PDD_MACHINE_CONFIG", &machine)
            .env("PDD_AUTOPILOT_STATE_DIR", sb.home.path().join("state"))
            .env_remove("GH_TOKEN")
            .output()
            .unwrap();
        let json: Value = serde_json::from_slice(&out.stdout)
            .or_else(|_| serde_json::from_slice(&out.stderr))
            .unwrap_or(Value::Null);
        (out.status.code().unwrap_or(-1), json)
    };
    let (code, m) = run(&["metrics", "--offline", "--json"]);
    assert_eq!(code, 0, "{m}");
    assert_eq!(m["repos"], serde_json::json!(["acme/my-service"]));
    assert_eq!(m["scope"], "autopilot");
    for (key, want) in [
        ("timezone", "America/New_York"),
        ("dayStart", "08:30"),
        ("label", "48h"),
        ("groupBy", "day"),
    ] {
        assert_eq!(m["window"][key], want, "window.{key}");
    }

    let (ap_code, ap) = run(&["autopilot", "--json"]);
    assert_eq!(ap_code, 0, "{ap}");
    assert_eq!(ap["schema_version"], "pdd.autopilot-guide.v1");
    assert_eq!(ap["skill"], "/autopilot");
}

#[test]
fn canonical_pdd_run_help_passthrough_and_removed_targets() {
    use pdd_cli::parser::ResolvedDirectTarget;

    let rt = |w: &str| match w {
        "todo" => Some(ResolvedDirectTarget {
            kind: "prompt".into(),
            operand: "prompts/todo.prompt.md".into(),
        }),
        "my-story" => Some(ResolvedDirectTarget {
            kind: "story".into(),
            operand: "my-story".into(),
        }),
        _ => None,
    };

    // 1. `pdd . --help`, `pdd help .`, and `pdd --fresh --help` print focused direct help (exit 0).
    for words in [
        &[".", "--help"][..],
        &[".", "-h"],
        &["help", "."],
        &["--fresh", "--help", "prompts/a.prompt.md"],
        &["--page", ".", "--help"],
    ] {
        let p = parse_argv(&argv(words), rt).unwrap_or_else(|e| panic!("{words:?}: {}", e.message));
        assert_eq!(p.local, "help", "{words:?}");
        assert_eq!(p.help_prefix, vec![".".to_string()], "{words:?}");
        assert!(!p.show_all, "{words:?}");
    }

    // 2. `pdd . --help --all`, `pdd . --all --help`, and `pdd help . --all` set show_all=true.
    for words in [
        &[".", "--help", "--all"][..],
        &[".", "--all", "--help"],
        &["help", ".", "--all"],
    ] {
        let p = parse_argv(&argv(words), rt).unwrap_or_else(|e| panic!("{words:?}: {}", e.message));
        assert_eq!(p.local, "help", "{words:?}");
        assert_eq!(p.help_prefix, vec![".".to_string()], "{words:?}");
        assert!(p.show_all, "{words:?}");
    }
    let sb = sandbox();
    let dot_all = pdd(&sb, &[".", "--help", "--all"]);
    assert_eq!(dot_all.code, 0);
    assert!(
        !dot_all.stdout.contains("app-map.json"),
        "app-map.json must not appear in pdd . --help --all:\n{}",
        dot_all.stdout
    );
    assert!(
        !dot_all.stdout.contains("--product"),
        "--product must not appear in pdd . --help --all:\n{}",
        dot_all.stdout
    );
    assert!(
        !dot_all.stdout.contains("pdd run"),
        "pdd run must not appear in pdd . --help --all:\n{}",
        dot_all.stdout
    );

    // 3. Bare post-target --help/-h shows focused CLI help (0 runtime calls); `-- --help` passes through.
    for words in [
        &["prompts/a.prompt.md", "--help"][..],
        &["prompts/a.prompt.md", "-h"],
        &["todo", "--help"],
        &["my-story", "--help"],
    ] {
        let p = parse_argv(&argv(words), rt).unwrap();
        assert_eq!(p.local, "help", "{words:?}");
        assert_eq!(p.help_prefix, vec![".".to_string()], "{words:?}");
        assert!(!p.show_all, "{words:?}");
    }
    let prompt_passthrough =
        parse_argv(&argv(&["prompts/a.prompt.md", "--", "--help"]), rt).unwrap();
    assert_eq!(prompt_passthrough.local, "runtime-try");
    assert_eq!(
        prompt_passthrough.operands,
        vec!["prompts/a.prompt.md", "--help"]
    );
    let slug_passthrough = parse_argv(&argv(&["todo", "--", "--help"]), rt).unwrap();
    assert_eq!(slug_passthrough.local, "runtime-try");
    assert_eq!(
        slug_passthrough.operands,
        vec!["prompts/todo.prompt.md", "--help"]
    );
    let story_passthrough = parse_argv(&argv(&["my-story", "--", "--help"]), rt).unwrap();
    assert_eq!(story_passthrough.local, "runtime-try");
    assert_eq!(story_passthrough.operands, vec!["my-story", "--help"]);

    // Real binary check: `pdd prompts/a.prompt.md --help` / `-h` exits 0 offline with 0 runtime calls.
    for help_args in [
        &["prompts/a.prompt.md", "--help"][..],
        &["prompts/a.prompt.md", "-h"],
    ] {
        let out = pdd(&sb, help_args);
        assert_eq!(out.code, 0, "{help_args:?}: {}", out.stderr);
        assert_eq!(out.stderr, "", "{help_args:?}");
        assert!(
            out.stdout.contains("<PROMPT.md|STORY|.>"),
            "{help_args:?}: {}",
            out.stdout
        );
    }

    // 4. Unknown `run` (no special tombstone), retired `app-map.json`, and `pdd product` fail (exit 2).
    for words in [
        &["run"][..],
        &["run", "--help"],
        &["run", "prompts/a.prompt.md"],
    ] {
        let err = parse_argv(&argv(words), rt).expect_err(&format!("{words:?} must fail"));
        assert_eq!(err.exit_code, 2, "{words:?}");
        assert_eq!(
            err.message, "Unknown command \"run\". Run pdd --help to see the commands.",
            "{words:?}"
        );
    }
    let help_run_err = parse_argv(&argv(&["help", "run"]), rt).expect_err("help run must fail");
    assert_eq!(help_run_err.exit_code, 2);
    assert_eq!(
        help_run_err.message,
        "Unknown help command \"run\". Run pdd --help to see the commands."
    );
    for words in [
        &["app-map.json"][..],
        &["--fresh", "app-map.json"],
        &["product"],
        &["product", "status"],
    ] {
        let err = parse_argv(&argv(words), rt).expect_err(&format!("{words:?} must fail"));
        assert_eq!(err.exit_code, 2, "{words:?}");
    }
}

#[test]
fn cli_ux_polish_parser_errors_inline_values_and_focused_help() {
    let sb = sandbox();
    let generic =
        "Unsupported command or options in pdd. Run pdd --help for local authoring tools.";

    // P0-1: specific, actionable single-line errors (exit 2), never generic fallback.
    let err_cases: &[(&[&str], &[&str])] = &[
        (&["owner"], &["pdd owner", "<file...>", "pdd owner --help"]),
        (
            &["accounts", "show"],
            &["pdd accounts show", "<label>", "pdd accounts show --help"],
        ),
        (
            &["completion"],
            &["pdd completion", "bash, zsh", "pdd completion --help"],
        ),
        (
            &["draw", "--theme", "sepia"],
            &["--theme", "sepia", "auto, light, dark", "pdd draw --help"],
        ),
        (
            &["test", "--timeout", "abc"],
            &["--timeout", "abc", "1..120", "pdd test --help"],
        ),
        (
            &["test", "--timeout", "999"],
            &["--timeout", "999", "1..120", "pdd test --help"],
        ),
        (
            &["lint", "--diff", "--diff"],
            &["--diff", "more than once", "pdd lint --help"],
        ),
        (
            &["accounts", "bogus"],
            &["bogus", "Valid subcommands:", "pdd accounts --help"],
        ),
        (
            &["vector", "bogus"],
            &["bogus", "export", "pdd vector --help"],
        ),
        (
            &["jit", "bogus"],
            &["bogus", "status", "compile", "invalidate", "pdd jit --help"],
        ),
        (
            &["lint", "--json=true"],
            &["--json", "does not take a value", "pdd lint --help"],
        ),
        (&["prove", "--base="], &["--base", "pdd prove --help"]),
        (
            &["lint", "--secret-flag=TOPSECRETVALUE"],
            &["--secret-flag", "pdd lint --help"],
        ),
    ];
    for (words, needles) in err_cases {
        let out = pdd(&sb, words);
        assert_eq!(out.code, 2, "{words:?}: {}", out.stderr);
        assert_eq!(out.stdout, "", "{words:?}");
        assert_eq!(out.stderr.lines().count(), 1, "{words:?}: {}", out.stderr);
        assert_ne!(out.stderr.trim(), generic, "{words:?}");
        assert!(
            !out.stderr.contains("TOPSECRETVALUE"),
            "unknown option error must not echo inline value: {}",
            out.stderr
        );
        for needle in *needles {
            assert!(
                out.stderr.contains(needle),
                "{words:?} missing {needle:?} in: {}",
                out.stderr
            );
        }
    }

    // P0-2: global --option=value parsing (preserving -- passthrough and wrapper passthrough).
    let p_timeout = parse_argv(&argv(&["test", "--timeout=5"]), |_| None).unwrap();
    assert_eq!(p_timeout.options["--timeout"].as_str(), Some("5"));

    let p_warn = parse_argv(&argv(&["lint", "--max-warnings=0"]), |_| None).unwrap();
    assert_eq!(p_warn.options["--max-warnings"].as_str(), Some("0"));

    let p_theme = parse_argv(&argv(&["draw", "--theme=dark"]), |_| None).unwrap();
    assert_eq!(p_theme.options["--theme"].as_str(), Some("dark"));

    let p_base = parse_argv(&argv(&["prove", "--base=main"]), |_| None).unwrap();
    assert_eq!(p_base.options["--base"].as_str(), Some("main"));

    let p_from = parse_argv(&argv(&["status", "--from=HEAD~1"]), |_| None).unwrap();
    assert_eq!(p_from.options["--from"].as_str(), Some("HEAD~1"));

    let p_step = parse_argv(&argv(&["test", "orders", "--step=s1", "--step=s2"]), |_| {
        None
    })
    .unwrap();
    assert_eq!(
        p_step.options["--step"].as_list(),
        Some(&["s1".to_string(), "s2".to_string()][..])
    );

    let p_call = parse_argv(
        &argv(&[
            "prompts/app.prompt.md",
            "--call=render",
            "--input={\"a\":\"x=y\"}",
        ]),
        |_| None,
    )
    .unwrap();
    assert_eq!(p_call.options["--call"].as_str(), Some("render"));
    assert_eq!(p_call.options["--input"].as_str(), Some("{\"a\":\"x=y\"}"));

    let p_passthrough = parse_argv(
        &argv(&["prompts/app.prompt.md", "--", "--timeout=5"]),
        |_| None,
    )
    .unwrap();
    assert_eq!(
        p_passthrough.operands,
        vec!["prompts/app.prompt.md", "--timeout=5"]
    );
    assert!(!p_passthrough.options.contains_key("--timeout"));

    let p_agy = parse_argv(
        &argv(&["agy", "--account=work", "--conversation=c1"]),
        |_| None,
    )
    .unwrap();
    assert_eq!(p_agy.operands, vec!["--account=work", "--conversation=c1"]);

    // P1: bare `pdd vector` prints `pdd vector --help` and exits 0.
    let vec_bare = pdd(&sb, &["vector"]);
    let vec_help = pdd(&sb, &["vector", "--help"]);
    assert_eq!(vec_bare.code, 0);
    assert_eq!(vec_bare.stderr, "");
    assert_eq!(vec_bare.stdout, vec_help.stdout);
    assert!(vec_bare.stdout.contains("Usage: pdd vector"));
    assert_lines_fit("pdd vector --help", &vec_bare.stdout, 79);

    // P1: focused --help pages for metrics, jit *, completion, and remaining accounts subcommands.
    let focused_pages: &[(&[&str], &[&str])] = &[
        (
            &["metrics", "--help"],
            &[
                "Usage: pdd metrics",
                "Options:",
                "--day-start",
                "9am-9am PT",
            ],
        ),
        (
            &["jit", "--help"],
            &["Usage: pdd jit", "status", "compile", "invalidate"],
        ),
        (
            &["jit", "status", "--help"],
            &["Usage: pdd jit status", "--json"],
        ),
        (
            &["jit", "compile", "--help"],
            &["Usage: pdd jit compile", "--operation", "--provider"],
        ),
        (
            &["jit", "invalidate", "--help"],
            &["Usage: pdd jit invalidate", "--all"],
        ),
        (
            &["completion", "--help"],
            &["Usage: pdd completion bash|zsh", "eval"],
        ),
        (
            &["accounts", "list", "--help"],
            &["Usage: pdd accounts list", "--verify"],
        ),
        (
            &["accounts", "show", "--help"],
            &["Usage: pdd accounts show LABEL", "--provider"],
        ),
        (
            &["accounts", "import", "--help"],
            &["Usage: pdd accounts import", "--from PATH"],
        ),
        (
            &["accounts", "next", "--help"],
            &["Usage: pdd accounts next", "--provider"],
        ),
        (
            &["accounts", "reset", "--help"],
            &["Usage: pdd accounts reset LABEL", "--dry-run"],
        ),
        (
            &["accounts", "pause", "--help"],
            &["Usage: pdd accounts pause LABEL"],
        ),
        (
            &["accounts", "unpause", "--help"],
            &["Usage: pdd accounts unpause LABEL"],
        ),
        (
            &["accounts", "accept", "--help"],
            &["Usage: pdd accounts accept INVITE"],
        ),
        (
            &["accounts", "unshare", "--help"],
            &["Usage: pdd accounts unshare", "--with"],
        ),
        (
            &["accounts", "leave", "--help"],
            &["Usage: pdd accounts leave LABEL", "direct or org/team"],
        ),
        (
            &["accounts", "remove", "--help"],
            &[
                "Usage: pdd accounts remove LABEL",
                "pdd accounts leave LABEL",
            ],
        ),
        (
            &["accounts", "log", "--help"],
            &["Usage: pdd accounts log LABEL", "--json"],
        ),
        (
            &["uninstall", "--help"],
            &["Usage: pdd uninstall", "--verbose"],
        ),
        (&["draw", "--help"], &["Usage: pdd draw", "--verbose"]),
    ];
    for (words, needles) in focused_pages {
        let out = pdd(&sb, words);
        assert_eq!(out.code, 0, "{words:?}: {}", out.stderr);
        assert_eq!(out.stderr, "", "{words:?}");
        assert_lines_fit(&format!("{words:?}"), &out.stdout, 79);
        assert!(
            !out.stdout.starts_with("PDD: prompt-driven development"),
            "{words:?} fell back to raw synopsis dump:\n{}",
            out.stdout
        );
        for needle in *needles {
            assert!(
                out.stdout.contains(needle),
                "{words:?} missing {needle:?}:\n{}",
                out.stdout
            );
        }
    }

    // P1: basic Story example restored in `pdd test --help` (<= 30 lines, <= 79 cols).
    let test_help = pdd(&sb, &["test", "--help"]);
    assert_eq!(test_help.code, 0);
    assert!(
        test_help.stdout.lines().count() <= 30,
        "pdd test --help exceeded 30 lines ({}):\n{}",
        test_help.stdout.lines().count(),
        test_help.stdout
    );
    assert_lines_fit("pdd test --help", &test_help.stdout, 79);
    assert!(
        test_help.stdout.contains("pdd test place-order --fresh"),
        "pdd test --help missing basic Story example:\n{}",
        test_help.stdout
    );
}

#[test]
fn cli_ux_polish_story_vectors_replay_on_the_binary() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let raw = fs::read_to_string(js_fixture("runtime/cli-ux-polish.json")).unwrap();
    let story = fs::read_to_string(repo_root.join("user_stories/cli-ux-polish.md")).unwrap();
    let raw_doc: Value = serde_json::from_str(&raw).unwrap();
    let compiled = pdd_core::scenario::compile_scenario(
        &raw_doc,
        "test/runtime/cli-ux-polish.json",
        Some("user_stories/cli-ux-polish.md"),
        Some(&story),
    );
    assert!(
        compiled.refusal().is_none(),
        "compile_scenario refused: {:?}",
        compiled.refusal()
    );
    let scenario = compiled.doc();
    let steps = scenario["steps"].as_array().unwrap();
    assert_eq!(steps.len(), 10);
    let sb = sandbox();
    for step in steps {
        let id = step["step_id"].as_str().unwrap();
        let words: Vec<&str> = step["input"]["argv"]
            .as_array()
            .unwrap()
            .iter()
            .map(|w| w.as_str().unwrap())
            .collect();
        let out = pdd(&sb, &words);
        let result = serde_json::json!({
            "exit_code": out.code,
            "stdout": out.stdout,
            "stderr": out.stderr,
        });
        for check in step["checks"].as_array().unwrap() {
            let path = check["path"].as_str().unwrap();
            let actual = result.pointer(path).unwrap();
            let want = &check["value"];
            match check["op"].as_str().unwrap() {
                "equals" => assert_eq!(actual, want, "{id} {path}"),
                "contains" => assert!(
                    actual.as_str().unwrap().contains(want.as_str().unwrap()),
                    "{id} {path}: expected {want} in {actual}"
                ),
                other => panic!("unexpected op {other} in {id}"),
            }
        }
    }
}

#[test]
fn no_repo_metadata_parses_across_test_run_shorthand_and_call() {
    use pdd_cli::parser::ResolvedDirectTarget;
    let rt = |w: &str| match w {
        "my-story" => Some(ResolvedDirectTarget {
            kind: "story".into(),
            operand: "my-story".into(),
        }),
        _ => None,
    };
    for words in [
        &["test", "--no-repo-metadata"][..],
        &["test", "my-story", "--fresh", "--no-repo-metadata"],
        &["--no-repo-metadata", "prompts/a.prompt.md"],
        &["prompts/a.prompt.md", "--no-repo-metadata"],
        &["my-story", "--no-repo-metadata"],
        &[".", "--no-repo-metadata"],
        &["my-story", "--call", "ping", "--no-repo-metadata"],
    ] {
        let plan =
            parse_argv(&argv(words), rt).unwrap_or_else(|e| panic!("{words:?}: {}", e.message));
        assert!(
            plan.options.contains_key("--no-repo-metadata"),
            "missing --no-repo-metadata for {words:?}"
        );
    }
    let test_plan = parse_argv(&argv(&["test", "--no-repo-metadata"]), rt).unwrap();
    assert!(pdd_cli::dispatch::build_test_check_options(&test_plan).no_repo_metadata);
    let run_plan = parse_argv(&argv(&["prompts/a.prompt.md", "--no-repo-metadata"]), rt).unwrap();
    assert!(pdd_cli::dispatch::build_try_options(&run_plan).no_repo_metadata);
}

#[test]
fn direct_entry_and_drop_run_story_criteria_and_updated_vectors_replay_on_binary() {
    use pdd_cli::parse_argv_with_entry;
    use pdd_core::project_entry::{resolve_project_entry, ProjectEntryResolution};

    // 1. Replay updated scenario JSONs (name-the-interpreter, new-command-names, cli-ux-polish)
    //    directly against the compiled `pdd` binary.
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for (scenario_rel, story_rel) in [
        (
            "runtime/name-the-interpreter.json",
            "user_stories/name-the-interpreter.md",
        ),
        (
            "runtime/new-command-names.json",
            "user_stories/new-command-names.md",
        ),
        (
            "runtime/cli-ux-polish.json",
            "user_stories/cli-ux-polish.md",
        ),
    ] {
        let raw = fs::read_to_string(js_fixture(scenario_rel)).unwrap();
        let story = fs::read_to_string(repo_root.join(story_rel)).unwrap();
        let raw_doc: Value = serde_json::from_str(&raw).unwrap();
        let compiled = pdd_core::scenario::compile_scenario(
            &raw_doc,
            &format!("test/{scenario_rel}"),
            Some(story_rel),
            Some(&story),
        );
        assert!(
            compiled.refusal().is_none(),
            "{scenario_rel} compile refused: {:?}",
            compiled.refusal()
        );
        for step in compiled.doc()["steps"].as_array().unwrap() {
            let id = step["step_id"].as_str().unwrap();
            assert_eq!(step["operation"], "runPdd", "{scenario_rel}:{id}");
            let words: Vec<&str> = step["input"]["argv"]
                .as_array()
                .unwrap()
                .iter()
                .map(|w| w.as_str().unwrap())
                .collect();
            let sb = sandbox();
            let out = pdd(&sb, &words);
            let result = serde_json::json!({
                "exit_code": out.code,
                "stdout": out.stdout,
                "stderr": out.stderr,
            });
            for check in step["checks"].as_array().unwrap() {
                if check["target"] != "result" {
                    continue;
                }
                let path = check["path"].as_str().unwrap();
                let actual = result.pointer(path).unwrap();
                let want = &check["value"];
                let label = format!(
                    "{scenario_rel}:{id} {path} {} {want}: {actual}",
                    check["op"]
                );
                match check["op"].as_str().unwrap() {
                    "equals" => assert_eq!(actual, want, "{label}"),
                    "contains" => assert!(
                        actual.as_str().unwrap().contains(want.as_str().unwrap()),
                        "{label}"
                    ),
                    "not_contains" => assert!(
                        !actual.as_str().unwrap().contains(want.as_str().unwrap()),
                        "{label}"
                    ),
                    other => panic!("unmapped op {other} in {scenario_rel}:{id}"),
                }
            }
        }
    }

    // 2. Criterion 1 (run-is-unknown-command): `run` behaves identically to any unknown command like `foobar`.
    let sb = sandbox();
    let foobar_out = pdd(&sb, &["foobar"]);
    let foobar_help_out = pdd(&sb, &["help", "foobar"]);
    for words in [
        &["run"][..],
        &["run", "prompts/inbox.prompt.md"],
        &["run", "--help"],
        &["run", "."],
    ] {
        let out = pdd(&sb, words);
        assert_eq!(out.code, 2, "{words:?}");
        assert_eq!(out.stdout, "", "{words:?}");
        assert_eq!(
            out.stderr, "Unknown command \"run\". Run pdd --help to see the commands.\n",
            "{words:?}"
        );
        assert!(!out.stderr.contains("was removed"), "{words:?}");
        assert_eq!(
            out.stderr.replace("\"run\"", "\"foobar\""),
            foobar_out.stderr,
            "{words:?}"
        );
    }
    for words in [&["help", "run"][..], &["help", "run", "--all"]] {
        let out = pdd(&sb, words);
        assert_eq!(out.code, 2, "{words:?}");
        assert_eq!(out.stdout, "", "{words:?}");
        assert_eq!(
            out.stderr, "Unknown help command \"run\". Run pdd --help to see the commands.\n",
            "{words:?}"
        );
        assert!(!out.stderr.contains("was removed"), "{words:?}");
        assert_eq!(
            out.stderr.replace("\"run\"", "\"foobar\""),
            foobar_help_out.stderr,
            "{words:?}"
        );
    }

    // 3. Criterion 2, 3, 4 (bare-pdd-uses-entry, bare-pdd-without-entry-prints-help, explicit-target-overrides-entry)
    let valid_entry = ProjectEntryResolution::ok("prompts/inbox.prompt.md".to_string());
    let bare_plan = parse_argv_with_entry(&[], Some(&valid_entry), |_| None).unwrap();
    assert_eq!(bare_plan.local, "runtime-try");
    assert_eq!(bare_plan.operands, vec!["prompts/inbox.prompt.md"]);

    let dot_page_plan =
        parse_argv_with_entry(&argv(&[".", "--page"]), Some(&valid_entry), |_| None).unwrap();
    assert_eq!(dot_page_plan.local, "runtime-try");
    assert_eq!(dot_page_plan.operands, vec!["prompts/inbox.prompt.md"]);
    assert!(dot_page_plan.options.contains_key("--page"));

    let page_dot_plan =
        parse_argv_with_entry(&argv(&["--page", "."]), Some(&valid_entry), |_| None).unwrap();
    assert_eq!(page_dot_plan.local, "runtime-try");
    assert_eq!(page_dot_plan.operands, vec!["prompts/inbox.prompt.md"]);
    assert!(page_dot_plan.options.contains_key("--page"));

    let explicit_plan = parse_argv_with_entry(
        &argv(&["prompts/settings.prompt.md"]),
        Some(&valid_entry),
        |_| None,
    )
    .unwrap();
    assert_eq!(explicit_plan.local, "runtime-try");
    assert_eq!(explicit_plan.operands, vec!["prompts/settings.prompt.md"]);

    let help_ignores_entry =
        parse_argv_with_entry(&argv(&["--help"]), Some(&valid_entry), |_| None).unwrap();
    assert_eq!(help_ignores_entry.local, "help");

    // 4. Criterion 5 (validate-pdd-json-entry): pure resolution rules.
    assert_eq!(
        resolve_project_entry(
            Some(r#"{"entry": "./prompts/inbox.prompt.md"}"#),
            Some(&["prompts/inbox.prompt.md".to_string()])
        ),
        ProjectEntryResolution::ok("prompts/inbox.prompt.md".to_string())
    );
    assert_eq!(
        resolve_project_entry(Some(r#"{"verify": {"test": "cargo test"}}"#), None),
        ProjectEntryResolution::absent()
    );
    for bad in [
        r#"{"entry": "../secrets.prompt.md"}"#,
        r#"{"entry": "prompts\\inbox.prompt.md"}"#,
        r#"{"entry": "/etc/passwd.prompt.md"}"#,
        r#"{"entry": "src/app.ts"}"#,
        r#"{"entry": 123}"#,
        "{not valid json",
    ] {
        let res = resolve_project_entry(Some(bad), None);
        assert!(res.present && !res.valid, "{bad}: {res:?}");
    }
    let missing_res = resolve_project_entry(
        Some(r#"{"entry": "prompts/missing.prompt.md"}"#),
        Some(&["prompts/inbox.prompt.md".to_string()]),
    );
    assert!(missing_res.present && !missing_res.valid);

    // 5. Criterion 6 (invalid-entry-blocks-bare-run) & explicit help always works offline on binary.
    for (pdd_json_content, expected_needles) in [
        (
            r#"{"entry": "prompts/missing.prompt.md"}"#,
            &["pdd.json", "\"entry\"", "prompts/missing.prompt.md"][..],
        ),
        (
            r#"{"entry": "../secrets.prompt.md"}"#,
            &["pdd.json", "\"entry\""][..],
        ),
        (r#"{"entry": "src/app.ts"}"#, &["pdd.json", "\"entry\""][..]),
        ("{not valid json", &["pdd.json"][..]),
    ] {
        let dir = sandbox();
        fs::write(dir.cwd.path().join("pdd.json"), pdd_json_content).unwrap();

        for blocked in [&[][..], &["."], &[".", "--page"], &["--page", "."]] {
            let out = pdd(&dir, blocked);
            assert_eq!(
                out.code, 2,
                "{pdd_json_content} {blocked:?}: {}",
                out.stderr
            );
            assert_eq!(out.stdout, "", "{pdd_json_content} {blocked:?}");
            for needle in expected_needles {
                assert!(
                    out.stderr.contains(needle),
                    "{pdd_json_content} {blocked:?} stderr lacks {needle:?}: {}",
                    out.stderr
                );
            }
        }

        // Explicit help flags always work offline even when pdd.json is invalid/malformed.
        for help_args in [
            &["--help"][..],
            &["-h"],
            &["help"],
            &[".", "--help"],
            &["help", "."],
            &["--page", ".", "--help"],
        ] {
            let out = pdd(&dir, help_args);
            assert_eq!(
                out.code, 0,
                "{pdd_json_content} {help_args:?}: {}",
                out.stderr
            );
            assert_eq!(out.stderr, "", "{pdd_json_content} {help_args:?}");
            assert!(
                out.stdout.contains("<PROMPT.md|STORY|.>"),
                "{pdd_json_content} {help_args:?}: {}",
                out.stdout
            );
        }
    }

    // Bare `pdd` with pdd.json omitting `"entry"` prints root help offline (exit 0).
    let no_entry_dir = sandbox();
    fs::write(
        no_entry_dir.cwd.path().join("pdd.json"),
        r#"{"verify": {"test": "cargo test"}}"#,
    )
    .unwrap();
    let bare_out = pdd(&no_entry_dir, &[]);
    assert_eq!(bare_out.code, 0);
    assert_eq!(bare_out.stderr, "");
    assert!(bare_out.stdout.contains("pdd <PROMPT.md|STORY|.>"));
    assert!(!bare_out.stdout.contains("pdd run"));
}
