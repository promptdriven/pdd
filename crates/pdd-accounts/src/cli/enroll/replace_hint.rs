// Prompt: prompts/cli/accounts-cli.prompt.md

//! Pre-login seat email lookup, sanitization, and bounded best-effort OS clipboard
//! copy for `pdd accounts add --label <label> --replace`.

use super::super::format::sanitize_status_text;
use super::super::share::{fetch_saved_accounts_list, is_owned_account};
use pdd_infra::redact::redact_secrets;
use regex::Regex;
use serde_json::Value;
use std::collections::BTreeMap;
use std::io::{self, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::thread;
use std::time::{Duration, Instant};

pub(super) const CLIPBOARD_TIMEOUT: Duration = Duration::from_secs(2);

const TOKEN_PREFIXES: &[&str] = &[
    "sk-",
    "gho_",
    "ghp_",
    "ghu_",
    "ghs_",
    "ghr_",
    "github_pat_",
    "pddg_",
    "pdd_",
    "ya29.",
    "1//",
];

pub(super) struct PreLoginReplaceHint {
    pub(super) preloaded_accounts: Option<(Vec<Value>, Vec<Value>)>,
    pub(super) line: Option<String>,
}

fn strip_ansi_sequences(raw: &str) -> String {
    static OSC_RE: OnceLock<Regex> = OnceLock::new();
    static CSI_RE: OnceLock<Regex> = OnceLock::new();
    static ESC_RE: OnceLock<Regex> = OnceLock::new();

    let no_osc = OSC_RE
        .get_or_init(|| Regex::new(r"\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)").expect("osc regex"))
        .replace_all(raw, "");
    let no_csi = CSI_RE
        .get_or_init(|| Regex::new(r"\x1b\[[0-9;?]*[ -/]*[@-~]").expect("csi regex"))
        .replace_all(&no_osc, "");
    ESC_RE
        .get_or_init(|| Regex::new(r"\x1b[@-Z\\-_]").expect("esc regex"))
        .replace_all(&no_csi, "")
        .into_owned()
}

fn is_bidi_or_control(ch: char) -> bool {
    ch.is_control()
        || matches!(
            ch,
            '\u{200e}' | '\u{200f}' | '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}'
        )
}

fn is_valid_email_local(local: &str) -> bool {
    !local.is_empty()
        && local.len() <= 64
        && !local.starts_with('.')
        && !local.ends_with('.')
        && !local.contains("..")
        && local
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'%' | b'+' | b'-'))
}

fn is_valid_email_domain(domain: &str) -> bool {
    if domain.is_empty()
        || domain.starts_with('.')
        || domain.ends_with('.')
        || domain.contains("..")
        || !domain.contains('.')
    {
        return false;
    }
    let labels: Vec<&str> = domain.split('.').collect();
    if labels.len() < 2 {
        return false;
    }
    for label in &labels {
        if label.is_empty()
            || label.len() > 63
            || label.starts_with('-')
            || label.ends_with('-')
            || !label
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'-')
        {
            return false;
        }
    }
    let Some(tld) = labels.last() else {
        return false;
    };
    (tld.len() >= 2 && tld.bytes().all(|b| b.is_ascii_alphabetic()))
        || (tld.len() >= 5 && tld.starts_with("xn--"))
}

fn looks_token_like(local: &str) -> bool {
    if TOKEN_PREFIXES
        .iter()
        .any(|prefix| local.starts_with(prefix))
    {
        return true;
    }
    local.starts_with("eyj") && local.contains('.')
}

/// Sanitize and validate a `provider_email` string for display and OS clipboard copy.
/// Strips ANSI escapes and control characters, trims surrounding whitespace, lowercases,
/// and rejects empty, multi-line, malformed, or token/secret-like values.
pub fn sanitize_clipboard_email(raw: &str) -> Option<String> {
    let stripped = strip_ansi_sequences(raw);
    if stripped.contains('\x1b') {
        return None;
    }
    let cleaned: String = stripped
        .chars()
        .map(|ch| if is_bidi_or_control(ch) { ' ' } else { ch })
        .collect();
    let trimmed = cleaned.trim();
    if trimmed.is_empty()
        || trimmed.chars().count() > 254
        || trimmed.chars().any(char::is_whitespace)
    {
        return None;
    }
    // Check secret redaction before lowercasing so case-sensitive remembered secrets are caught.
    if redact_secrets(trimmed, &[]) != trimmed {
        return None;
    }
    let email = trimmed.to_ascii_lowercase();
    if redact_secrets(&email, &[]) != email {
        return None;
    }
    let (local, domain) = email.split_once('@')?;
    if domain.contains('@') || !is_valid_email_local(local) || !is_valid_email_domain(domain) {
        return None;
    }
    if looks_token_like(local) {
        return None;
    }
    Some(email)
}

pub fn is_clipboard_copy_allowed(
    stdin_is_tty: bool,
    stdout_is_tty: bool,
    env: &BTreeMap<String, String>,
) -> bool {
    let in_ci = env.get("CI").is_some_and(|val| {
        let trimmed = val.trim();
        trimmed.eq_ignore_ascii_case("true") || trimmed == "1"
    });
    !in_ci && stdin_is_tty && stdout_is_tty
}

fn clipboard_candidates(
    env: &BTreeMap<String, String>,
) -> Vec<(&'static str, &'static [&'static str])> {
    #[cfg(target_os = "macos")]
    {
        let _ = env;
        vec![("pbcopy", &[])]
    }
    #[cfg(target_os = "linux")]
    {
        let mut cmds: Vec<(&'static str, &'static [&'static str])> = Vec::with_capacity(3);
        if env
            .get("WAYLAND_DISPLAY")
            .is_some_and(|val| !val.trim().is_empty())
        {
            cmds.push(("wl-copy", &[]));
        }
        cmds.push(("xclip", &["-selection", "clipboard"]));
        cmds.push(("xsel", &["--clipboard", "--input"]));
        cmds
    }
    #[cfg(target_os = "windows")]
    {
        let _ = env;
        vec![("clip", &[])]
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
    {
        let _ = env;
        Vec::new()
    }
}

fn run_clipboard_command(
    program: &str,
    args: &[&str],
    text: &str,
    env: &BTreeMap<String, String>,
    deadline: Instant,
) -> Option<bool> {
    if Instant::now() >= deadline {
        return Some(false);
    }
    let mut clip_env = env.clone();
    crate::core::types::remove_herdr_pane_env(&mut clip_env);
    let mut child = Command::new(program)
        .args(args)
        .env_clear()
        .envs(&clip_env)
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .ok()?;

    let write_ok = if let Some(mut stdin) = child.stdin.take() {
        let wrote = stdin.write_all(text.as_bytes()).is_ok() && stdin.flush().is_ok();
        drop(stdin);
        wrote
    } else {
        false
    };

    if !write_ok {
        let _ = child.kill();
        let _ = child.wait();
        return Some(false);
    }

    loop {
        match child.try_wait() {
            Ok(Some(status)) => return Some(status.success()),
            Ok(None) => {
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Some(false);
                }
                thread::sleep(Duration::from_millis(10));
            }
            Err(_) => {
                let _ = child.kill();
                let _ = child.wait();
                return Some(false);
            }
        }
    }
}

/// Best-effort OS clipboard write with a strict total timeout across platform tools.
/// Closes stdin immediately and reaps/kills any child on timeout so no zombies remain.
pub fn copy_text_to_clipboard(
    text: &str,
    env: &BTreeMap<String, String>,
    timeout: Duration,
) -> bool {
    if text.is_empty() || text.chars().any(is_bidi_or_control) {
        return false;
    }
    let deadline = Instant::now() + timeout;
    for (program, args) in clipboard_candidates(env) {
        if Instant::now() >= deadline {
            return false;
        }
        if let Some(true) = run_clipboard_command(program, args, text, env, deadline) {
            return true;
        }
    }
    false
}

pub(super) fn find_owned_seat_for_replace<'a>(
    accounts: &'a [Value],
    provider: &str,
    target_label: &str,
) -> Option<&'a Value> {
    accounts.iter().find(|acc| {
        is_owned_account(acc)
            && acc.get("provider").and_then(Value::as_str) == Some(provider)
            && acc
                .get("label")
                .and_then(Value::as_str)
                .is_some_and(|label| label.eq_ignore_ascii_case(target_label))
    })
}

pub(super) fn prepare_replace_email_hint(
    provider: &str,
    target_label: &str,
    existing_accounts: Option<&[Value]>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdin_is_tty: bool,
    stdout_is_tty: bool,
) -> PreLoginReplaceHint {
    let preloaded_accounts = if existing_accounts.is_some() {
        None
    } else {
        match fetch_saved_accounts_list(cwd, env) {
            Ok(listed) => Some(listed.into_parts()),
            Err(_) => {
                return PreLoginReplaceHint {
                    preloaded_accounts: None,
                    line: None,
                };
            }
        }
    };

    let accounts_slice = existing_accounts.unwrap_or_else(|| {
        preloaded_accounts
            .as_ref()
            .map_or(&[][..], |(accs, _)| accs.as_slice())
    });

    let Some(seat) = find_owned_seat_for_replace(accounts_slice, provider, target_label) else {
        return PreLoginReplaceHint {
            preloaded_accounts,
            line: None,
        };
    };

    let Some(email) = seat
        .get("provider_email")
        .and_then(Value::as_str)
        .and_then(sanitize_clipboard_email)
    else {
        return PreLoginReplaceHint {
            preloaded_accounts,
            line: None,
        };
    };

    let raw_label = seat
        .get("label")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty())
        .unwrap_or(target_label);
    let cleaned_label = sanitize_status_text(Some(raw_label));
    let display_label = if cleaned_label.is_empty() {
        target_label.to_string()
    } else {
        cleaned_label
    };

    let copied = is_clipboard_copy_allowed(stdin_is_tty, stdout_is_tty, env)
        && copy_text_to_clipboard(&email, env, CLIPBOARD_TIMEOUT);

    let line = if copied {
        format!("Replacing {display_label} ({email}) — copied email to clipboard.")
    } else {
        format!("Replacing {display_label} ({email}).")
    };

    PreLoginReplaceHint {
        preloaded_accounts,
        line: Some(line),
    }
}

pub(super) fn emit_replace_hint_line(line: &str) {
    let mut stdout = io::stdout();
    let _ = writeln!(stdout, "{line}");
    let _ = stdout.flush();
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn sanitize_clipboard_email_accepts_and_normalizes_valid_emails() {
        assert_eq!(
            sanitize_clipboard_email("Maya@Example.COM\n").as_deref(),
            Some("maya@example.com")
        );
        assert_eq!(
            sanitize_clipboard_email("\x1b[31m  maya+work@sub.example.com \x1b[0m\r\n").as_deref(),
            Some("maya+work@sub.example.com")
        );
        assert_eq!(
            sanitize_clipboard_email("maya@example.com\x1b]52;c;AAAA\x07").as_deref(),
            Some("maya@example.com")
        );
    }

    #[test]
    fn sanitize_clipboard_email_rejects_secrets_controls_and_invalid_shapes() {
        for bad in [
            "",
            "   ",
            "not-an-email",
            "maya@localhost",
            "@example.com",
            "maya@",
            "maya@example.com\nsecond-line",
            "maya@example.com extra",
            "sk-ant-oat01-secret@example.com",
            "gho_1234567890abcdef@example.com",
            "pddg_secret@example.com",
            "ya29.token@example.com",
            "1//refresh@example.com",
            "eyJhbGciOi.eyJzdWIi@example.com",
            "maya@example..com",
            "maya\x1b@example.com",
        ] {
            assert_eq!(
                sanitize_clipboard_email(bad),
                None,
                "expected rejection for {bad:?}"
            );
        }
    }

    #[test]
    fn clipboard_copy_gate_respects_ci_and_tty() {
        let empty = BTreeMap::new();
        assert!(is_clipboard_copy_allowed(true, true, &empty));
        assert!(!is_clipboard_copy_allowed(false, true, &empty));
        assert!(!is_clipboard_copy_allowed(true, false, &empty));
        assert!(!is_clipboard_copy_allowed(false, false, &empty));

        for ci_val in ["true", "TRUE", "1", " true "] {
            let env = BTreeMap::from([("CI".to_string(), ci_val.to_string())]);
            assert!(!is_clipboard_copy_allowed(true, true, &env));
        }
        let non_ci = BTreeMap::from([("CI".to_string(), "false".to_string())]);
        assert!(is_clipboard_copy_allowed(true, true, &non_ci));
    }

    #[test]
    fn find_owned_seat_matches_only_owned_non_revoked_same_provider() {
        let accounts = vec![
            json!({"account_id": "a1", "label": "team-seat", "provider": "codex", "is_owner": false, "shared": true, "provider_email": "owner@example.com"}),
            json!({"account_id": "a2", "label": "old-seat", "provider": "codex", "is_owner": true, "revoked": true, "provider_email": "old@example.com"}),
            json!({"account_id": "a3", "label": "Maya-Work", "provider": "claude", "is_owner": true, "revoked": false, "provider_email": "claude@example.com"}),
            json!({"account_id": "a4", "label": "Maya-Work", "provider": "codex", "is_owner": true, "revoked": false, "provider_email": "maya@example.com"}),
        ];
        assert!(find_owned_seat_for_replace(&accounts, "codex", "team-seat").is_none());
        assert!(find_owned_seat_for_replace(&accounts, "codex", "old-seat").is_none());
        let matched = find_owned_seat_for_replace(&accounts, "codex", "maya-work").unwrap();
        assert_eq!(matched["account_id"], "a4");
        let matched_claude = find_owned_seat_for_replace(&accounts, "claude", "maya-work").unwrap();
        assert_eq!(matched_claude["account_id"], "a3");
    }

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[test]
    fn clipboard_copy_uses_path_shim_fallback_and_timeout() {
        use std::fs;
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir().unwrap();
        let out_file = dir.path().join("copied.txt");
        let args_file = dir.path().join("args.txt");

        let write_shim = |name: &str, body: &str| {
            let p = dir.path().join(name);
            fs::write(&p, format!("#!/bin/sh\n{body}\n")).unwrap();
            fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
        };

        let env_with_path = |extra: &[(&str, &str)]| {
            let mut env = BTreeMap::new();
            env.insert("PATH".to_string(), dir.path().display().to_string());
            for (k, v) in extra {
                env.insert((*k).to_string(), (*v).to_string());
            }
            env
        };

        // 1. Missing clipboard binary returns false cleanly.
        let empty_env = env_with_path(&[]);
        assert!(!copy_text_to_clipboard(
            "maya@example.com",
            &empty_env,
            Duration::from_millis(500)
        ));

        // 2. Primary platform tool copies exact email bytes.
        #[cfg(target_os = "macos")]
        let primary = "pbcopy";
        #[cfg(target_os = "linux")]
        let primary = "xclip";

        write_shim(
            primary,
            &format!(
                "printf '%s' \"$*\" > '{}'\nIFS= read -r line; printf '%s' \"$line\" > '{}'",
                args_file.display(),
                out_file.display()
            ),
        );
        assert!(copy_text_to_clipboard(
            "maya@example.com",
            &empty_env,
            Duration::from_secs(2)
        ));
        assert_eq!(fs::read_to_string(&out_file).unwrap(), "maya@example.com");
        #[cfg(target_os = "linux")]
        assert_eq!(
            fs::read_to_string(&args_file).unwrap(),
            "-selection clipboard"
        );

        // 3. Control characters are rejected before spawning anything.
        let _ = fs::remove_file(&out_file);
        assert!(!copy_text_to_clipboard(
            "maya@example.com\n",
            &empty_env,
            Duration::from_secs(2)
        ));
        assert!(!out_file.exists());

        // 4. Linux fallback: failing xclip falls back to xsel; WAYLAND_DISPLAY prefers wl-copy.
        #[cfg(target_os = "linux")]
        {
            write_shim("xclip", "exit 1");
            write_shim(
                "xsel",
                &format!(
                    "IFS= read -r line; printf '%s' \"$line\" > '{}'",
                    out_file.display()
                ),
            );
            assert!(copy_text_to_clipboard(
                "fallback@example.com",
                &empty_env,
                Duration::from_secs(2)
            ));
            assert_eq!(
                fs::read_to_string(&out_file).unwrap(),
                "fallback@example.com"
            );

            let wl_out = dir.path().join("wl.txt");
            write_shim(
                "wl-copy",
                &format!(
                    "IFS= read -r line; printf '%s' \"$line\" > '{}'",
                    wl_out.display()
                ),
            );
            let wayland_env = env_with_path(&[("WAYLAND_DISPLAY", "wayland-0")]);
            assert!(copy_text_to_clipboard(
                "wayland@example.com",
                &wayland_env,
                Duration::from_secs(2)
            ));
            assert_eq!(fs::read_to_string(&wl_out).unwrap(), "wayland@example.com");
        }

        // 5. Wedged clipboard tool times out within budget and is killed/reaped.
        write_shim(primary, "exec /bin/sleep 10");
        #[cfg(target_os = "linux")]
        let _ = fs::remove_file(dir.path().join("xsel"));
        let start = Instant::now();
        assert!(!copy_text_to_clipboard(
            "maya@example.com",
            &empty_env,
            Duration::from_millis(150)
        ));
        assert!(
            start.elapsed() < Duration::from_secs(2),
            "clipboard timeout exceeded: {:?}",
            start.elapsed()
        );
    }
}
