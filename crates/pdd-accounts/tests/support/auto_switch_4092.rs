//! Dedicated regression tests for issue #4092:
//! PDD stops taking over stock `codex` and `claude` commands (`accounts auto on` removed,
//! legacy blocks automatically removed on upgrade, `accounts auto` removed,
//! zero `unalias`/`functions -e` emission).

use pdd_accounts::cli::auto_switch::{
    cleanup_installed_auto_switch_blocks, format_auto_switch_cleanup_notice, has_auto_switch_block,
    remove_auto_switch_block, AUTO_BEGIN, AUTO_END,
};
use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::process::Command;
use tempfile::tempdir;

fn legacy_sh_block() -> String {
    format!(
        "{AUTO_BEGIN}\nunalias codex claude 2>/dev/null || true\ncodex() {{ PDD_CODEX_AUTO_FAIL_OPEN=1 command pdd-codex \"$@\"; }}\nclaude() {{ PDD_CLAUDE_AUTO_FAIL_OPEN=1 command pdd-claude \"$@\"; }}\n{AUTO_END}\n"
    )
}

fn legacy_fish_block() -> String {
    format!(
        "{AUTO_BEGIN}\nfunctions -e codex claude 2>/dev/null; or true\nfunction codex --wraps codex\n  command pdd-codex $argv\nend\n{AUTO_END}"
    )
}

#[test]
fn auto_on_is_removed_points_to_pdd_wrappers_and_never_touches_profiles() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    fs::create_dir_all(&home).unwrap();
    fs::write(home.join(".zshrc"), "alias claude='echo mine'\n").unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());

    let res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.auto",
        operands: &["on".to_string()],
        options: &BTreeMap::new(),
        cwd: tmp.path(),
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(res.exit_code(), 2, "auto on must exit 2: {}", res.message());
    assert!(
        res.message().contains("pdd codex") && res.message().contains("pdd claude"),
        "must mention pdd codex & pdd claude: {}",
        res.message()
    );
    assert_eq!(
        fs::read_to_string(home.join(".zshrc")).unwrap(),
        "alias claude='echo mine'\n"
    );
    assert!(!home.join(".bashrc").exists());
    assert!(!home.join(".config/fish/config.fish").exists());
}

#[test]
fn remove_auto_switch_block_preserves_surrounding_lines_and_boundary_cases() {
    // 1. Single newline before block + trailing line after block must NEVER fuse lines.
    let single_nl = format!(
        "alias claude='echo my-claude'\n{AUTO_BEGIN}\nunalias codex claude\n{AUTO_END}\nexport PATH=\"$HOME/bin:$PATH\"\n"
    );
    assert_eq!(
        remove_auto_switch_block(&single_nl),
        "alias claude='echo my-claude'\nexport PATH=\"$HOME/bin:$PATH\"\n"
    );

    // 2. A user-authored blank line before the block is outside the markers and preserved verbatim.
    let double_nl = format!("alias codex='echo my-codex'\n\n{}", legacy_sh_block());
    assert_eq!(
        remove_auto_switch_block(&double_nl),
        "alias codex='echo my-codex'\n\n"
    );

    // 3. Fish config without trailing newline after AUTO_END.
    let fish_no_nl = format!("set -gx EDITOR nvim\n{}", legacy_fish_block());
    assert_eq!(
        remove_auto_switch_block(&fish_no_nl),
        "set -gx EDITOR nvim\n"
    );

    // 4. CRLF line endings and preceding blank line preserved verbatim.
    let crlf = format!(
        "alias claude='echo win'\r\n\r\n{AUTO_BEGIN}\r\nunalias codex claude\r\n{AUTO_END}\r\n"
    );
    assert_eq!(
        remove_auto_switch_block(&crlf),
        "alias claude='echo win'\r\n\r\n"
    );

    // 5. Unclosed AUTO_BEGIN without AUTO_END is left untouched (fail-safe).
    let unclosed = format!("export KEEP=1\n{AUTO_BEGIN}\nexport STILL_MINE=1\n");
    assert!(!has_auto_switch_block(&unclosed));
    assert_eq!(remove_auto_switch_block(&unclosed), unclosed);

    // 6. Multiple blocks in one file are all removed.
    let multi =
        format!("line1\n{AUTO_BEGIN}\na\n{AUTO_END}\nline2\n{AUTO_BEGIN}\nb\n{AUTO_END}\nline3\n");
    assert_eq!(remove_auto_switch_block(&multi), "line1\nline2\nline3\n");

    // 7. Multi-byte UTF-8 characters immediately before AUTO_BEGIN never panic and stay intact.
    let utf8_single = format!("echo \"café\"\n{AUTO_BEGIN}\nunalias codex claude\n{AUTO_END}\n");
    assert!(has_auto_switch_block(&utf8_single));
    assert_eq!(remove_auto_switch_block(&utf8_single), "echo \"café\"\n");

    let utf8_double = format!(
        "echo \"café 🚀\"\n\n{AUTO_BEGIN}\nunalias codex claude\n{AUTO_END}\nexport OK=1\n"
    );
    assert_eq!(
        remove_auto_switch_block(&utf8_double),
        "echo \"café 🚀\"\n\nexport OK=1\n"
    );

    // 8. Marker text inside a quoted string / substring on a user line is ignored by both
    //    has_auto_switch_block and remove_auto_switch_block.
    let quoted_only = format!("echo \"{AUTO_BEGIN}\"\nexport USER_LINE=1\necho \"{AUTO_END}\"\n");
    assert!(!has_auto_switch_block(&quoted_only));
    assert_eq!(remove_auto_switch_block(&quoted_only), quoted_only);

    let quoted_before_real = format!(
        "echo \"{AUTO_BEGIN}\"\nexport USER_LINE=1\n{AUTO_BEGIN}\nunalias codex claude\n{AUTO_END}\nexport AFTER=2\n"
    );
    assert!(has_auto_switch_block(&quoted_before_real));
    assert_eq!(
        remove_auto_switch_block(&quoted_before_real),
        format!("echo \"{AUTO_BEGIN}\"\nexport USER_LINE=1\nexport AFTER=2\n")
    );

    // 9. An unclosed whole-line opener before a later valid block preserves the earlier
    //    unclosed opener and intervening user lines, removing ONLY the inner matched block.
    let unclosed_then_real = format!(
        "{AUTO_BEGIN}\nexport USER_BETWEEN=1\n{AUTO_BEGIN}\nunalias codex claude\n{AUTO_END}\nexport USER_AFTER=2\n"
    );
    assert!(has_auto_switch_block(&unclosed_then_real));
    assert_eq!(
        remove_auto_switch_block(&unclosed_then_real),
        format!("{AUTO_BEGIN}\nexport USER_BETWEEN=1\nexport USER_AFTER=2\n")
    );
}

#[test]
fn upgrade_cleanup_removes_all_three_profiles_preserves_symlinks_mode_and_is_idempotent() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let dotfiles = tmp.path().join("dotfiles");
    let fish_dir = home.join(".config/fish");
    fs::create_dir_all(&dotfiles).unwrap();
    fs::create_dir_all(&fish_dir).unwrap();

    // Symlinked .zshrc with mode 0600
    let target_zshrc = dotfiles.join("zshrc");
    fs::write(
        &target_zshrc,
        format!("alias claude='echo my-zsh-claude'\n\n{}", legacy_sh_block()),
    )
    .unwrap();
    fs::set_permissions(&target_zshrc, fs::Permissions::from_mode(0o600)).unwrap();
    symlink(&target_zshrc, home.join(".zshrc")).unwrap();

    // Regular .bashrc with lines before and after
    fs::write(
        home.join(".bashrc"),
        format!(
            "alias claude='echo my-bash-claude'\n{}export KEEP_AFTER=1\n",
            legacy_sh_block()
        ),
    )
    .unwrap();

    // Fish config without trailing newline
    fs::write(
        fish_dir.join("config.fish"),
        format!(
            "alias claude 'echo my-fish-claude'\n{}",
            legacy_fish_block()
        ),
    )
    .unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());

    // First cleanup removes all three and formats one single-line notice.
    let removed = cleanup_installed_auto_switch_blocks(&env);
    assert_eq!(removed.len(), 3, "must remove all 3 profiles: {removed:?}");
    let notice = format_auto_switch_cleanup_notice(&removed).expect("must emit notice");
    assert!(
        !notice.contains('\n'),
        "notice must be a single line: {notice}"
    );
    assert!(
        notice.contains(".zshrc") && notice.contains(".bashrc") && notice.contains("config.fish")
    );
    assert!(notice.contains("pdd-codex") && notice.contains("pdd-claude"));

    // Verify symlink & permissions preserved
    assert!(fs::symlink_metadata(home.join(".zshrc"))
        .unwrap()
        .file_type()
        .is_symlink());
    assert_eq!(
        fs::metadata(&target_zshrc).unwrap().permissions().mode() & 0o777,
        0o600
    );

    // Verify exact cleaned contents (blank line outside markers preserved verbatim)
    assert_eq!(
        fs::read_to_string(&target_zshrc).unwrap(),
        "alias claude='echo my-zsh-claude'\n\n"
    );
    assert_eq!(
        fs::read_to_string(home.join(".bashrc")).unwrap(),
        "alias claude='echo my-bash-claude'\nexport KEEP_AFTER=1\n"
    );
    assert_eq!(
        fs::read_to_string(fish_dir.join("config.fish")).unwrap(),
        "alias claude 'echo my-fish-claude'\n"
    );

    // Second cleanup is a no-op with zero notice.
    let removed_again = cleanup_installed_auto_switch_blocks(&env);
    assert!(removed_again.is_empty());
    assert!(format_auto_switch_cleanup_notice(&removed_again).is_none());
}

#[test]
fn accounts_status_after_upgrade_never_reports_auto_switch_on() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::write(
        home.join(".bashrc"),
        format!("alias codex='echo my-codex'\n\n{}", legacy_sh_block()),
    )
    .unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state.to_string_lossy().into_owned(),
    );
    // Point to closed/unreachable URL so status fails open to local state cleanly without network.
    env.insert(
        "PDD_ACCOUNTS_URL".to_string(),
        "http://127.0.0.1:1".to_string(),
    );
    env.insert(
        "PDD_TOKEN".to_string(),
        "fixture-placeholder-val".to_string(),
    );

    let opts = BTreeMap::new();
    let res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.status",
        operands: &[],
        options: &opts,
        cwd: tmp.path(),
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(res.exit_code(), 0);
    assert!(
        res.message().contains("Auto-switch:  off"),
        "human status must report Auto-switch: off"
    );
    assert!(!res.message().contains("Auto-switch:  on"));

    let mut json_opts = BTreeMap::new();
    json_opts.insert("--json".to_string(), AccountsOptionValue::Flag(true));
    let res_json = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.status",
        operands: &[],
        options: &json_opts,
        cwd: tmp.path(),
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(res_json.exit_code(), 0);
    let parsed: serde_json::Value = serde_json::from_str(res_json.message()).unwrap();
    assert_eq!(parsed["auto_switch"]["enabled"], false);
    assert_eq!(parsed["auto_switch"]["profiles"], serde_json::json!([]));
}

#[test]
fn real_bash_type_shows_user_alias_and_stock_binary_after_cleanup() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let fake_bin = tmp.path().join("bin");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&fake_bin).unwrap();

    let codex_bin = fake_bin.join("codex");
    crate::test_executable::write_executable(&codex_bin, "#!/bin/sh\necho stock-codex\n", 0o755);

    let claude_bin = fake_bin.join("claude");
    crate::test_executable::write_executable(&claude_bin, "#!/bin/sh\necho stock-claude\n", 0o755);

    let bashrc = home.join(".bashrc");
    fs::write(
        &bashrc,
        format!(
            "alias claude='echo personal-claude'\n\n{}",
            legacy_sh_block()
        ),
    )
    .unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    let removed = cleanup_installed_auto_switch_blocks(&env);
    assert_eq!(removed, vec![bashrc.clone()]);

    let path_env = format!(
        "{}:{}",
        fake_bin.display(),
        std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string())
    );
    let out = Command::new("bash")
        .args([
            "-c",
            &format!(
                "shopt -s expand_aliases\nsource '{}'\ntype claude\ntype codex\nclaude\ncodex\n",
                bashrc.display()
            ),
        ])
        .env("HOME", &home)
        .env("PATH", &path_env)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = stdout.lines().collect();
    assert!(
        lines[0].contains("claude is aliased to"),
        "stdout:\n{stdout}"
    );
    assert_eq!(lines[1], format!("codex is {}", codex_bin.display()));
    assert_eq!(lines[2], "personal-claude");
    assert_eq!(lines[3], "stock-codex");
}

#[test]
fn auto_switch_module_never_contains_unalias_or_fish_erase_generators() {
    let src = fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/cli/auto_switch.rs"),
    )
    .unwrap();
    assert!(
        !src.contains("unalias codex") && !src.contains("functions -e codex"),
        "auto_switch.rs must never emit unalias or functions -e for stock commands"
    );
}
