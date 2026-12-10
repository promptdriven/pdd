use pdd_core::cli_version::current_cli_version;
use pdd_prove::runner::{run_prove_with_options, ProveOptions, ProveRequest};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::TempDir;

fn git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "Test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn make_prove_repo(pdd_json: Option<&str>) -> TempDir {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    fs::write(root.join("README.md"), "# Demo\n").unwrap();
    if let Some(cfg) = pdd_json {
        fs::write(root.join("pdd.json"), cfg).unwrap();
    }
    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "base"]);
    git(root, &["checkout", "-q", "-b", "feat"]);
    fs::write(root.join("README.md"), "# Demo updated\n").unwrap();
    git(root, &["add", "README.md"]);
    git(root, &["commit", "-q", "-m", "update docs"]);
    dir
}

fn prove_json(root: &Path) -> pdd_prove::runner::ProveOutput {
    let env = BTreeMap::new();
    let req = ProveRequest {
        cwd: root,
        base: Some("main"),
        test: None,
        expect: None,
        overlay: None,
        setup: None,
        timeout_minutes: 2,
        json: true,
        env: &env,
    };
    let opts = ProveOptions {
        focused: false,
        require_clean: false,
        verbose: false,
        explicit_timeout_minutes: Some(2),
        idle_timeout_ms: None,
        repeat_loop_threshold: None,
    };
    run_prove_with_options(&req, &opts)
}

#[test]
fn prove_records_cli_version_check_for_unconstrained_matching_drifted_and_malformed() {
    // 1. Unconstrained (omits cli_version / min_cli_version) -> Proved cleanly
    let r1 = make_prove_repo(Some(r#"{"verify":{"test":"true"}}"#));
    let out1 = prove_json(r1.path());
    assert_eq!(out1.exit_code, 0);
    assert_eq!(out1.outcome, "Proved");
    let rec1 = out1.receipt.unwrap();
    assert_eq!(rec1["cliVersionCheck"]["status"], "unconstrained");
    assert_eq!(rec1["cliVersionCheck"]["drifted"], false);

    // 2. Matching pin -> Proved cleanly
    let ver = current_cli_version();
    let r2 = make_prove_repo(Some(&format!(
        r#"{{"cli_version":"^{ver}","min_cli_version":"0.1.0","verify":{{"test":"true"}}}}"#
    )));
    let out2 = prove_json(r2.path());
    assert_eq!(out2.exit_code, 0);
    let rec2 = out2.receipt.unwrap();
    assert_eq!(rec2["cliVersionCheck"]["status"], "ok");
    assert_eq!(rec2["cliVersionCheck"]["drifted"], false);
    assert_eq!(rec2["cliVersionCheck"]["cliVersion"], format!("^{ver}"));
    assert_eq!(rec2["cliVersionCheck"]["minCliVersion"], "0.1.0");

    // 3. Drifted min_cli_version -> warning emitted & recorded in receipt without breaking Proved
    let r3 = make_prove_repo(Some(
        r#"{"min_cli_version":"99.0.0","verify":{"test":"true"}}"#,
    ));
    let out3 = prove_json(r3.path());
    assert_eq!(out3.exit_code, 0);
    let rec3 = out3.receipt.unwrap();
    assert_eq!(rec3["cliVersionCheck"]["status"], "drift");
    assert_eq!(rec3["cliVersionCheck"]["drifted"], true);
    assert_eq!(rec3["cliVersionCheck"]["minCliVersion"], "99.0.0");
    assert!(rec3["lint"]["warnings"]
        .as_array()
        .unwrap()
        .iter()
        .any(|w| w.as_str().unwrap_or("").contains("cli-version-drift")));

    // 4. Malformed constraint -> recorded as invalid + warning
    let r4 = make_prove_repo(Some(
        r#"{"cli_version":"not-a-semver","verify":{"test":"true"}}"#,
    ));
    let out4 = prove_json(r4.path());
    assert_eq!(out4.exit_code, 0);
    let rec4 = out4.receipt.unwrap();
    assert_eq!(rec4["cliVersionCheck"]["status"], "invalid");
    assert_eq!(rec4["cliVersionCheck"]["drifted"], false);
    assert!(rec4["lint"]["warnings"]
        .as_array()
        .unwrap()
        .iter()
        .any(|w| w
            .as_str()
            .unwrap_or("")
            .contains("invalid-cli-version-constraint")));
}
