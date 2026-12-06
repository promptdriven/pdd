//! #3947: `pdd test --help --all` must not describe the retired client-side call cap.

use std::process::Command;

#[test]
fn test_help_says_the_interpreter_sets_the_default_call_limit() {
    let home = tempfile::tempdir().expect("tempdir");
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(["test", "--help", "--all"])
        .current_dir(home.path())
        .env("HOME", home.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .expect("run pdd");
    assert_eq!(out.status.code(), Some(0));
    // Help is word-wrapped, so compare with single spaces.
    let help = String::from_utf8_lossy(&out.stdout)
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    assert!(!help.contains("12 calls per step"), "{help}");
    assert!(!help.contains("at least 18"), "{help}");
    assert!(
        help.contains("Without --max-calls, the interpreter sets the call limit"),
        "{help}"
    );
}
