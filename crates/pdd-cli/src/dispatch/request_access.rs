// Prompt: prompts/cli/pdd-cli.prompt.md

use super::RunCliOptions;
use crate::parser::OptionValue;
use pdd_accounts::cloud::client::{cloud_accounts_request, CloudRequestOptions};
use pdd_accounts::core::types::CloudAccountsError;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_setup::CloudAccessStatus;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};
use std::time::{Duration, Instant};

const ENDPOINT: &str = "/v1/accounts/request-access";
const TERMS_URL: &str = "https://promptdriven.ai/terms-of-service";
const PRIVACY_URL: &str = "https://promptdriven.ai/privacy-policy";
const USE_CASES: [&str; 4] = ["personal", "business", "research", "enterprise"];
const SKIPPED: &str = "  • Skipped. Request access later with `pdd request-access`.";
const JOINED: [&str; 3] = [
    "  ✓ You're on the Prompt Interpreter waitlist. We review every request by hand and email you when you're in.",
    "    Check anytime with `pdd request-access --status`.",
    "    Say hi on Discord: https://discord.gg/Yp4RTh8bG7",
];

fn line(text: &str) {
    let _ = write_stdout_epipe_safe(&format!("{text}\n"));
}

fn fail(text: &str, code: i32) -> i32 {
    write_stderr_safe(&format!("{text}\n"));
    code
}

fn ask_stdin(question: &str) -> Option<String> {
    let _ = write_stdout_epipe_safe(question);
    let _ = io::stdout().flush();
    let mut response = String::new();
    (io::stdin().read_line(&mut response).ok()? != 0).then(|| response.trim().to_owned())
}

fn ask_reader<R: BufRead, W: Write>(
    reader: &mut R,
    writer: &mut W,
    question: &str,
) -> Option<String> {
    let _ = write!(writer, "{question}");
    let _ = writer.flush();
    let mut response = String::new();
    (reader.read_line(&mut response).ok()? != 0).then(|| response.trim().to_owned())
}

fn content(snapshot: &Value, key: &str) -> String {
    snapshot[key]
        .as_str()
        .unwrap_or("")
        .chars()
        .filter(|character| !character.is_control())
        .collect()
}

fn show(snapshot: &Value) {
    let state = content(snapshot, "status");
    line(&format!(
        "Status: {}",
        match state.as_str() {
            "pending" => "pending review",
            "not_requested" => "not requested",
            other => other,
        }
    ));
    let reviewed = content(snapshot, "reviewed_at");
    let requested = content(snapshot, "requested_at");
    let date = if reviewed.is_empty() {
        requested
    } else {
        reviewed
    };
    if !date.is_empty() {
        line(&format!("Date: {date}"));
    }
    match state.as_str() {
        "rejected" => {
            let reason = content(snapshot, "rejection_reason");
            if !reason.is_empty() {
                line(&format!("Reason: {reason}"));
            }
        }
        "approved" => line("You can now run `pdd test` and direct prompt execution."),
        "not_requested" => line("Submit with `pdd request-access`."),
        "pending" => line("Check later with `pdd request-access --status`."),
        _ => {}
    }
}

fn send(
    opts: &RunCliOptions<'_>,
    method: &str,
    body: Option<&Value>,
    timeout: Duration,
) -> Result<Value, CloudAccountsError> {
    let result = cloud_accounts_request(
        method,
        ENDPOINT,
        &CloudRequestOptions {
            body,
            cwd: opts.cwd,
            env: opts.env,
            timeout_ms: timeout.as_millis().max(1) as i64,
            max_retries: Some(0),
            deadline_ms: None,
        },
    )?;
    if !matches!(
        result["status"].as_str(),
        Some("not_requested" | "pending" | "approved" | "rejected")
    ) || content(&result, "current_terms_version").is_empty()
    {
        return Err(CloudAccountsError::new(
            "Invalid access snapshot.",
            "invalid_response",
        ));
    }
    Ok(result)
}

fn service_error(error: CloudAccountsError) -> i32 {
    let message = match (error.status(), error.code()) {
        (401, _) | (_, "missing_auth_token") => "Sign in with `gh auth login` and try again.",
        (_, "terms_version_changed") => {
            "Terms changed. Review the current Terms and run `pdd request-access` again."
        }
        (_, "account_suspended") => "This account is suspended. Contact PDD support.",
        (_, "identity_conflict") => {
            "Your GitHub identity has conflicting access records. Contact PDD support."
        }
        _ => "PDD Cloud could not complete this request. Check with `pdd request-access --status`.",
    };
    fail(message, 1)
}

pub(super) fn run(options: &BTreeMap<String, OptionValue>, opts: &RunCliOptions<'_>) -> i32 {
    let status_only = options.contains_key("--status");
    let wait = options.contains_key("--wait");
    let accept = options.contains_key("--accept-terms");
    let mut use_case = options
        .get("--use-case")
        .and_then(OptionValue::as_str)
        .map(str::to_owned);
    let read_only = status_only || wait;
    let interactive = opts.stdin_is_tty && opts.stdout_is_tty;
    if (status_only && wait) || (read_only && (accept || use_case.is_some())) {
        return fail(
            "Use --status or --wait separately from submission flags.",
            2,
        );
    }
    if !read_only && !interactive && (!accept || use_case.is_none()) {
        return fail(
            "Noninteractive submission requires --accept-terms and --use-case.",
            2,
        );
    }
    if use_case
        .as_deref()
        .is_some_and(|value| !USE_CASES.contains(&value))
    {
        return fail("Choose personal, business, research, or enterprise.", 2);
    }
    let request_timeout = Duration::from_secs(65);
    let mut snapshot = match send(opts, "GET", None, request_timeout) {
        Ok(snapshot) => snapshot,
        Err(error) => return service_error(error),
    };
    if wait {
        let deadline = Instant::now() + Duration::from_secs(600);
        while snapshot["status"] == "pending" {
            std::thread::sleep(
                deadline
                    .saturating_duration_since(Instant::now())
                    .min(Duration::from_secs(15)),
            );
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                return fail(
                    "Timed out while access was pending. Check with `pdd request-access --status`.",
                    1,
                );
            }
            snapshot = match send(opts, "GET", None, remaining.min(request_timeout)) {
                Ok(snapshot) => snapshot,
                Err(error) => return service_error(error),
            };
        }
        show(&snapshot);
        return i32::from(snapshot["status"] != "approved");
    }
    if status_only
        || !matches!(
            snapshot["status"].as_str(),
            Some("not_requested" | "rejected")
        )
    {
        show(&snapshot);
        return 0;
    }

    let mut project = None;
    let version = content(&snapshot, "current_terms_version");
    if interactive && (!accept || use_case.is_none()) {
        line(&format!(
            "Signed in to GitHub as @{}.",
            content(&snapshot, "github_login"),
        ));
        if use_case.is_none() {
            use_case = ask_stdin("Intended use case [personal/business/research/enterprise]? ");
        }
        if !use_case
            .as_deref()
            .is_some_and(|value| USE_CASES.contains(&value))
        {
            return fail("Choose personal, business, research, or enterprise.", 1);
        }
        project = ask_stdin("What will you build? (optional) ");
        if project.is_none() {
            return fail("Request canceled.", 1);
        }
        line(&format!("Terms of Service ({version}): {TERMS_URL}"));
        line(&format!("Privacy Policy: {PRIVACY_URL}"));
        if !accept
            && !matches!(
                ask_stdin("Accept? [y/N] ")
                    .map(|value| value.to_ascii_lowercase())
                    .as_deref(),
                Some("y" | "yes")
            )
        {
            return fail("Terms acceptance is required to request access.", 1);
        }
    }
    let mut body = json!({
        "accept_terms": true,
        "terms_version": version,
        "use_case": use_case,
    });
    if let Some(project) = project.filter(|project| !project.is_empty()) {
        body["project_description"] = json!(project);
    }
    match send(opts, "POST", Some(&body), request_timeout) {
        Ok(snapshot) => {
            show(&snapshot);
            0
        }
        Err(error) => service_error(error),
    }
}

/// Lines `pdd setup` prints for an existing application; `None` when no request exists.
pub(crate) fn setup_status_lines(snapshot: &Value) -> Option<Vec<String>> {
    match snapshot["status"].as_str()? {
        "approved" => Some(vec!["  ✓ Prompt Interpreter access active.".to_owned()]),
        "pending" => Some(vec![
            "  • Prompt Interpreter access: pending review. Check anytime with `pdd request-access --status`."
                .to_owned(),
        ]),
        "rejected" => {
            let mut lines = vec!["  • Prompt Interpreter access: not approved.".to_owned()];
            let reason = content(snapshot, "rejection_reason");
            if !reason.is_empty() {
                lines.push(format!("    Reason: {reason}"));
            }
            lines.push("    Update it with `pdd request-access`.".to_owned());
            Some(lines)
        }
        _ => None,
    }
}

fn offer_io<R: BufRead, W: Write>(
    opts: &RunCliOptions<'_>,
    interactive: bool,
    yes: bool,
    stdin: &mut R,
    stdout: &mut W,
) -> Result<CloudAccessStatus, CloudAccountsError> {
    if !interactive || yes {
        let _ = writeln!(
            stdout,
            "  • Check or request Prompt Interpreter access with `pdd request-access`."
        );
        return Ok(CloudAccessStatus::Skipped);
    }
    let snapshot = send(opts, "GET", None, Duration::from_secs(15))?;
    let current_status = snapshot["status"].as_str().unwrap_or("");
    if matches!(current_status, "approved" | "pending") {
        if let Some(lines) = setup_status_lines(&snapshot) {
            for text in lines {
                let _ = writeln!(stdout, "{text}");
            }
        }
        return Ok(if current_status == "approved" {
            CloudAccessStatus::Approved
        } else {
            CloudAccessStatus::Pending
        });
    }
    if current_status == "rejected" {
        if let Some(lines) = setup_status_lines(&snapshot) {
            for text in lines {
                let _ = writeln!(stdout, "{text}");
            }
        }
    }
    let version = content(&snapshot, "current_terms_version");
    let login = content(&snapshot, "github_login");
    if !login.is_empty() {
        let _ = writeln!(stdout, "  • Request Prompt Interpreter access as @{login}.");
    }
    let _ = writeln!(stdout, "    Terms of Service ({version}): {TERMS_URL}");
    let _ = writeln!(stdout, "    Privacy Policy: {PRIVACY_URL}");
    let reply = ask_reader(
        stdin,
        stdout,
        "  Request Prompt Interpreter access now (or enter an invite code)? [Y/n] ",
    );
    let Some(raw_reply) = reply else {
        let _ = writeln!(stdout, "{SKIPPED}");
        return Ok(if current_status == "rejected" {
            CloudAccessStatus::Rejected
        } else {
            CloudAccessStatus::Skipped
        });
    };
    let lower = raw_reply.to_ascii_lowercase();
    if matches!(lower.as_str(), "n" | "no") {
        let _ = writeln!(stdout, "{SKIPPED}");
        return Ok(if current_status == "rejected" {
            CloudAccessStatus::Rejected
        } else {
            CloudAccessStatus::Skipped
        });
    }
    let invite_code = if matches!(lower.as_str(), "" | "y" | "yes") {
        None
    } else {
        Some(raw_reply)
    };
    let mut body = json!({
        "accept_terms": true,
        "terms_version": version,
        "use_case": "personal",
    });
    if let Some(code) = invite_code {
        body["invite_code"] = json!(code);
    }
    let result = send(opts, "POST", Some(&body), Duration::from_secs(65))?;
    if result["status"] == "approved" {
        let _ = writeln!(stdout, "  ✓ Prompt Interpreter access active.");
        Ok(CloudAccessStatus::Approved)
    } else {
        for text in JOINED {
            let _ = writeln!(stdout, "{text}");
        }
        Ok(CloudAccessStatus::Pending)
    }
}

/// Called by `pdd setup` Step 2 when GitHub auth is detected.
/// Never crashes setup; returns `CloudAccessStatus` so Step 4 knows whether
/// PDD Cloud accounts are available and Step 6 accurately reports status.
pub(super) fn offer_from_setup_io<R: BufRead, W: Write>(
    opts: &RunCliOptions<'_>,
    interactive: bool,
    yes: bool,
    stdin: &mut R,
    stdout: &mut W,
) -> CloudAccessStatus {
    match offer_io(opts, interactive, yes, stdin, stdout) {
        Ok(status) => status,
        Err(error) => {
            let msg = match (error.status(), error.code()) {
                (401, _) | (_, "missing_auth_token") => {
                    "  • Run `gh auth login`, then `pdd request-access` to enable Prompt Interpreter access."
                }
                _ => {
                    "  • Could not reach Prompt Interpreter service. Request access later with `pdd request-access`."
                }
            };
            let _ = writeln!(stdout, "{msg}");
            CloudAccessStatus::Offline
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn setup_offer_shows_existing_status_and_asks_only_without_a_request() {
        let lines = |value: Value| setup_status_lines(&value);
        assert_eq!(
            lines(json!({ "status": "approved" })),
            Some(vec!["  ✓ Prompt Interpreter access active.".to_owned()])
        );
        assert!(lines(json!({ "status": "pending" })).unwrap()[0].contains("pending review"));
        assert_eq!(
            lines(json!({ "status": "rejected", "rejection_reason": "Add detail" })),
            Some(vec![
                "  • Prompt Interpreter access: not approved.".to_owned(),
                "    Reason: Add detail".to_owned(),
                "    Update it with `pdd request-access`.".to_owned(),
            ])
        );
        assert_eq!(lines(json!({ "status": "not_requested" })), None);
        assert!(JOINED[2].ends_with("https://discord.gg/Yp4RTh8bG7"));
    }

    #[test]
    fn invalid_arguments_return_usage_before_credentials_or_transport() {
        let environment = BTreeMap::new();
        let opts = RunCliOptions {
            cwd: std::path::Path::new("."),
            env: &environment,
            package_root: None,
            current_bin: None,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stderr_is_tty: false,
        };
        for options in [
            BTreeMap::new(),
            BTreeMap::from([
                ("--status".to_owned(), OptionValue::Flag),
                ("--wait".to_owned(), OptionValue::Flag),
            ]),
            BTreeMap::from([
                ("--accept-terms".to_owned(), OptionValue::Flag),
                (
                    "--use-case".to_owned(),
                    OptionValue::Text("invalid".to_owned()),
                ),
            ]),
        ] {
            assert_eq!(run(&options, &opts), 2);
        }
    }

    #[test]
    fn rejected_waitlist_status_allows_resubmission_via_post() {
        use std::io::{Read, Write};
        use std::net::TcpListener;
        use std::sync::{Arc, Mutex};

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let methods = Arc::new(Mutex::new(Vec::<String>::new()));
        let methods_srv = Arc::clone(&methods);
        let handle = std::thread::spawn(move || {
            for _ in 0..2 {
                let (mut stream, _) = listener.accept().unwrap();
                let mut buf = [0u8; 4096];
                let n = stream.read(&mut buf).unwrap_or(0);
                let req = String::from_utf8_lossy(&buf[..n]);
                let method = req.split_whitespace().next().unwrap_or("").to_string();
                let is_post = method == "POST";
                methods_srv.lock().unwrap().push(method);
                let body = if is_post {
                    r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice"}"#
                } else {
                    r#"{"status":"rejected","rejection_reason":"Add project detail","current_terms_version":"2026-01","github_login":"alice"}"#
                };
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                    body.len(),
                    body
                );
                let _ = stream.write_all(resp.as_bytes());
            }
        });

        let mut env = BTreeMap::new();
        env.insert("PDD_ACCOUNTS_URL".to_owned(), format!("http://{addr}"));
        env.insert("GH_TOKEN".to_owned(), "gho_test_resubmit".to_owned());
        let opts = RunCliOptions {
            cwd: std::path::Path::new("."),
            env: &env,
            package_root: None,
            current_bin: None,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stderr_is_tty: false,
        };
        let options = BTreeMap::from([
            ("--accept-terms".to_owned(), OptionValue::Flag),
            (
                "--use-case".to_owned(),
                OptionValue::Text("personal".to_owned()),
            ),
        ]);
        assert_eq!(run(&options, &opts), 0);
        handle.join().unwrap();
        assert_eq!(*methods.lock().unwrap(), vec!["GET", "POST"]);
    }
}
