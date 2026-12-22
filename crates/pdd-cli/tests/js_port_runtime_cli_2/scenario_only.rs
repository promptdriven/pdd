use super::{fake_runtime, pdd, sandbox, CLOSED};
use pdd_cli::parse_argv;
use std::fs;
use tempfile::tempdir;

#[test]
fn scenario_only_is_a_boolean_option_for_hosted_tests_and_remote_lint() {
    use pdd_cli::dispatch::{build_lint_remote_check_options, build_test_check_options};
    use pdd_cli::OptionValue;

    let project = tempdir().unwrap();
    let root = project.path();
    let sb = sandbox();
    let cases = [
        (
            &[
                "test",
                "tests/demo.json",
                "--scenario-only",
                "--no-jit",
                "--fresh",
            ][..],
            false,
        ),
        (
            &["lint", "--remote", "tests/demo.json", "--scenario-only"][..],
            true,
        ),
    ];
    for (args, lint) in cases {
        let argv = args
            .iter()
            .map(|arg| (*arg).to_string())
            .collect::<Vec<_>>();
        let plan = parse_argv(&argv, |_| None).unwrap();
        assert_eq!(
            plan.options.get("--scenario-only"),
            Some(&OptionValue::Flag)
        );
        let options = if lint {
            build_lint_remote_check_options(&plan)
        } else {
            build_test_check_options(&plan)
        };
        assert!(options.scenario_only);
        assert_eq!(options.remote, lint);

        for extra in [&["--help"][..], &["--help", "--all"]] {
            let help = [args, extra].concat();
            let (code, out, err) = pdd(root, &sb, CLOSED, &help);
            assert_eq!(code, 0, "{err}");
            assert!(out.contains("--scenario-only"), "{out}");
        }
    }
}

#[test]
fn scenario_only_rejects_invalid_invocations_before_runtime_dispatch() {
    let project = tempdir().unwrap();
    let root = project.path();
    fs::create_dir(root.join("tests")).unwrap();
    let sb = sandbox();
    let (origin, seen) = fake_runtime(|_| panic!("invalid invocation reached the runtime"));
    let cases = [
        (
            &["test", "demo", "--scenario-only=foo"][..],
            "does not take a value",
        ),
        (
            &["test", "demo", "--scenario-only="],
            "does not take a value",
        ),
        (
            &["lint", "demo", "--scenario-only"],
            "requires pdd lint --remote",
        ),
        (
            &["lint", "--scenario-only", "--ai"],
            "requires pdd lint --remote",
        ),
        (&["test", "--scenario-only"], "requires explicit"),
        (
            &["lint", "--remote", "--scenario-only"],
            "requires explicit",
        ),
        (&["test", "--scenario-only", "tests"], "Directory operands"),
        (&["test", "--scenario-only", " . "], "Directory operands"),
        (&["test", "--scenario-only", " .. "], "Directory operands"),
        (&["test", "--scenario-only", "path/ "], "Directory operands"),
        (
            &["test", "--scenario-only", "path\\ "],
            "Directory operands",
        ),
        (&["test", "--scenario-only", " "], "Directory operands"),
        (
            &["test", "--scenario-only", "--read", "BATCH"],
            "combined with --read",
        ),
        (
            &["test", "--scenario-only", "--retry-unresolved"],
            "combined with --retry-unresolved",
        ),
        (
            &["test", "--scenario-only", "--offline"],
            "combined with --offline",
        ),
        (
            &["test", "--scenario-only", "--step=add"],
            "combined with --step",
        ),
        (
            &["test", "--scenario-only", "--target=code"],
            "combined with --target",
        ),
        (
            &["lint", "--remote", "--scenario-only", "--ai"],
            "combined with --ai",
        ),
        (
            &["lint", "--remote", "--scenario-only", "--fix"],
            "combined with --fix",
        ),
    ];
    for (args, message) in cases {
        let (code, out, err) = pdd(root, &sb, &origin, args);
        assert_eq!(code, 2, "{args:?}: {out}\n{err}");
        assert!(err.contains(message), "{args:?}: {err}");
    }
    assert!(seen.lock().unwrap().is_empty());
}
