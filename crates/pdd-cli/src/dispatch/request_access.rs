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

const SETUP_ACCESS_TIMEOUT: Duration = Duration::from_secs(20);
const SETUP_ACCESS_ATTEMPTS: usize = 3;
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

fn show_lines(snapshot: &Value) -> Vec<String> {
    let mut lines = Vec::new();
    let state = content(snapshot, "status");
    lines.push(format!(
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
        lines.push(format!("Date: {date}"));
    }
    match state.as_str() {
        "rejected" => {
            let reason = content(snapshot, "rejection_reason");
            if !reason.is_empty() {
                lines.push(format!("Reason: {reason}"));
            }
        }
        "approved" => lines.push(
            "You can now run `pdd test` and `pdd run <PROMPT.md|STORY|.>` (or open your coding agent to build and run in Prompt Space)."
                .to_owned(),
        ),
        "not_requested" => lines.push("Submit with `pdd request-access`.".to_owned()),
        "pending" => lines.push("Check later with `pdd request-access --status`.".to_owned()),
        _ => {}
    }
    lines
}

fn show(snapshot: &Value) {
    for text in show_lines(snapshot) {
        line(&text);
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

fn service_error_message(error: &CloudAccountsError, status_only: bool) -> String {
    match (error.status(), error.code()) {
        (401, _) | (_, "missing_auth_token") => {
            "Sign in with `gh auth login` and try again.".to_owned()
        }
        (_, "terms_version_changed") => {
            "Terms changed. Review the current Terms and run `pdd request-access` again.".to_owned()
        }
        (_, "account_suspended") => {
            "This account is suspended. Contact PDD support.".to_owned()
        }
        (_, "identity_conflict") => {
            "Your GitHub identity has conflicting access records. Contact PDD support.".to_owned()
        }
        (status, _) if status > 0 && status_only => {
            format!("PDD Cloud could not complete this request (HTTP {status}). Try again later.")
        }
        (_, _) if status_only => {
            "PDD Cloud could not complete this request. Try again later.".to_owned()
        }
        (status, _) if status > 0 => format!(
            "PDD Cloud could not complete this request (HTTP {status}). Check with `pdd request-access --status`."
        ),
        _ => "PDD Cloud could not complete this request. Check with `pdd request-access --status`."
            .to_owned(),
    }
}

fn service_error(error: CloudAccountsError, status_only: bool) -> i32 {
    fail(&service_error_message(&error, status_only), 1)
}

fn is_connection_error(error: &CloudAccountsError) -> bool {
    error.status() == 0 && matches!(error.code(), "network_error" | "timeout")
}

fn check_setup_access(opts: &RunCliOptions<'_>) -> Result<Value, CloudAccountsError> {
    for _ in 1..SETUP_ACCESS_ATTEMPTS {
        match send(opts, "GET", None, SETUP_ACCESS_TIMEOUT) {
            Err(error) if is_connection_error(&error) => {}
            result => return result,
        }
    }
    send(opts, "GET", None, SETUP_ACCESS_TIMEOUT)
}

fn setup_error_message(error: &CloudAccountsError, checking: bool) -> String {
    match (error.status(), error.code()) {
        (401, _) | (_, "missing_auth_token") => {
            "  • Run `gh auth login`, then `pdd request-access` to enable Prompt Interpreter access."
                .to_owned()
        }
        (status, _) if status > 0 => format!(
            "  • Prompt Interpreter service returned HTTP {status}. Request access later with `pdd request-access`."
        ),
        (_, "invalid_response") => {
            "  • Prompt Interpreter service returned an unexpected response. Request access later with `pdd request-access`."
                .to_owned()
        }
        _ if checking && is_connection_error(error) => {
            "  • Couldn't check your access (no connection). Run `pdd request-access --status`."
                .to_owned()
        }
        _ if checking => {
            "  • Couldn't check your access. Run `pdd request-access --status`.".to_owned()
        }
        _ => {
            "  • Could not submit your access request. Check with `pdd request-access --status`."
                .to_owned()
        }
    }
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
        Err(error) => return service_error(error, status_only),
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
                Err(error) => return service_error(error, false),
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
        Err(error) => service_error(error, false),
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

/// Report the access status without submitting anything (`pdd setup --yes`).
fn setup_status_only<W: Write>(snapshot: &Value, stdout: &mut W) -> CloudAccessStatus {
    match setup_status_lines(snapshot) {
        Some(lines) => {
            for text in lines {
                let _ = writeln!(stdout, "{text}");
            }
        }
        None => {
            let _ = writeln!(
                stdout,
                "  • Prompt Interpreter access not requested yet. Requesting it accepts the Terms of Service, so it is listed under Next for you."
            );
        }
    }
    match snapshot["status"].as_str().unwrap_or("") {
        "approved" => CloudAccessStatus::Approved,
        "pending" => CloudAccessStatus::Pending,
        "rejected" => CloudAccessStatus::Rejected,
        _ => CloudAccessStatus::Skipped,
    }
}

fn offer_io<R: BufRead, W: Write>(
    opts: &RunCliOptions<'_>,
    interactive: bool,
    yes: bool,
    stdin: &mut R,
    stdout: &mut W,
) -> Result<CloudAccessStatus, CloudAccountsError> {
    if !interactive && !yes {
        let _ = writeln!(
            stdout,
            "  • Check or request Prompt Interpreter access with `pdd request-access`."
        );
        return Ok(CloudAccessStatus::Skipped);
    }
    let snapshot = match check_setup_access(opts) {
        Ok(snapshot) => snapshot,
        Err(error) => {
            let _ = writeln!(stdout, "{}", setup_error_message(&error, true));
            return Ok(CloudAccessStatus::Offline);
        }
    };
    let current_status = snapshot["status"].as_str().unwrap_or("");
    if yes {
        // `--yes` only reads the status: requesting access accepts the Terms for a person.
        return Ok(setup_status_only(&snapshot, stdout));
    }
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
    if matches!(result["status"].as_str(), Some("approved" | "rejected")) {
        Ok(setup_status_only(&result, stdout))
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
            let _ = writeln!(stdout, "{}", setup_error_message(&error, false));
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
        let approved_lines = show_lines(&json!({ "status": "approved" }));
        assert_eq!(
            approved_lines,
            vec![
                "Status: approved".to_owned(),
                "You can now run `pdd test` and `pdd run <PROMPT.md|STORY|.>` (or open your coding agent to build and run in Prompt Space)."
                    .to_owned(),
            ]
        );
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

    #[test]
    fn setup_yes_only_reads_the_access_status_and_never_submits_a_request() {
        use std::io::{Cursor, Read, Write};
        use std::net::TcpListener;
        use std::sync::{Arc, Mutex};

        for (status, expected) in [
            ("not_requested", CloudAccessStatus::Skipped),
            ("pending", CloudAccessStatus::Pending),
            ("approved", CloudAccessStatus::Approved),
        ] {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            let methods = Arc::new(Mutex::new(Vec::<String>::new()));
            let seen = Arc::clone(&methods);
            let handle = std::thread::spawn(move || {
                let (mut stream, _) = listener.accept().unwrap();
                let mut buf = [0u8; 4096];
                let n = stream.read(&mut buf).unwrap_or(0);
                let req = String::from_utf8_lossy(&buf[..n]).into_owned();
                seen.lock()
                    .unwrap()
                    .push(req.split_whitespace().next().unwrap_or("").to_owned());
                let body = format!(
                    r#"{{"status":"{status}","current_terms_version":"2026-01","github_login":"sam"}}"#
                );
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                    body.len(),
                    body
                );
                let _ = stream.write_all(resp.as_bytes());
            });
            let mut env = BTreeMap::new();
            env.insert("PDD_ACCOUNTS_URL".to_owned(), format!("http://{addr}"));
            env.insert("GH_TOKEN".to_owned(), "gho_test_yes".to_owned());
            let opts = RunCliOptions {
                cwd: std::path::Path::new("."),
                env: &env,
                package_root: None,
                current_bin: None,
                stdin_is_tty: false,
                stdout_is_tty: false,
                stderr_is_tty: false,
            };
            let mut stdin = Cursor::new(Vec::<u8>::new());
            let mut stdout = Vec::<u8>::new();
            let got = offer_from_setup_io(&opts, false, true, &mut stdin, &mut stdout);
            handle.join().unwrap();
            let out = String::from_utf8_lossy(&stdout);
            assert_eq!(got, expected, "{status}: {out}");
            assert_eq!(*methods.lock().unwrap(), vec!["GET"], "{status}");
            assert!(!out.contains("? [Y/n]"), "{out}");
            if status == "not_requested" {
                assert!(out.contains("access not requested yet"), "{out}");
            }
        }
    }

    #[test]
    fn setup_retries_connection_failures_before_reporting_approval() {
        use std::io::{Cursor, Read};
        use std::net::TcpListener;

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap();
        listener.set_nonblocking(true).unwrap();
        let server = std::thread::spawn(move || {
            let deadline = Instant::now() + Duration::from_secs(5);
            let mut requests = Vec::new();
            while requests.len() < 3 && Instant::now() < deadline {
                let (mut stream, _) = match listener.accept() {
                    Ok(connection) => connection,
                    Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                        std::thread::sleep(Duration::from_millis(5));
                        continue;
                    }
                    Err(error) => panic!("{error}"),
                };
                stream
                    .set_read_timeout(Some(Duration::from_secs(1)))
                    .unwrap();
                let mut buffer = [0; 4096];
                let count = stream.read(&mut buffer).unwrap();
                let request = String::from_utf8_lossy(&buffer[..count]);
                requests.push(request.lines().next().unwrap_or_default().to_owned());
                if requests.len() == 3 {
                    let body = r#"{"status":"approved","current_terms_version":"2026-01"}"#;
                    write!(
                        stream,
                        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                        body.len()
                    )
                    .unwrap();
                }
            }
            requests
        });

        let env = BTreeMap::from([
            ("PDD_ACCOUNTS_URL".to_owned(), format!("http://{address}")),
            ("GH_TOKEN".to_owned(), "gho_test_retry".to_owned()),
        ]);
        let opts = RunCliOptions {
            cwd: std::path::Path::new("."),
            env: &env,
            package_root: None,
            current_bin: None,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stderr_is_tty: false,
        };
        let mut stdout = Vec::new();
        let status = offer_from_setup_io(&opts, false, true, &mut Cursor::new([]), &mut stdout);
        let requests = server.join().unwrap();
        assert_eq!(requests, ["GET /v1/accounts/request-access HTTP/1.1"; 3]);
        assert_eq!(status, CloudAccessStatus::Approved);
        assert_eq!(
            String::from_utf8(stdout).unwrap(),
            "  ✓ Prompt Interpreter access active.\n"
        );
    }

    #[test]
    fn setup_offer_reports_http_status_separately_from_network_errors() {
        use std::io::{Cursor, Read, Write};
        use std::net::TcpListener;

        for (status_line, expected_status) in [
            ("404 Not Found", "HTTP 404"),
            ("500 Internal Server Error", "HTTP 500"),
        ] {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            let status_line_owned = status_line.to_owned();
            let handle = std::thread::spawn(move || {
                let (mut stream, _) = listener.accept().unwrap();
                let mut buf = [0u8; 4096];
                let _ = stream.read(&mut buf);
                let body = r#"{"detail":"not found"}"#;
                let resp = format!(
                    "HTTP/1.1 {status_line_owned}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                    body.len(),
                    body
                );
                let _ = stream.write_all(resp.as_bytes());
            });

            let mut env = BTreeMap::new();
            env.insert("PDD_ACCOUNTS_URL".to_owned(), format!("http://{addr}"));
            env.insert("GH_TOKEN".to_owned(), "gho_test_http_err".to_owned());
            let opts = RunCliOptions {
                cwd: std::path::Path::new("."),
                env: &env,
                package_root: None,
                current_bin: None,
                stdin_is_tty: true,
                stdout_is_tty: true,
                stderr_is_tty: true,
            };
            let mut stdin = Cursor::new(Vec::<u8>::new());
            let mut stdout = Vec::<u8>::new();
            let status = offer_from_setup_io(&opts, true, false, &mut stdin, &mut stdout);
            handle.join().unwrap();
            let out = String::from_utf8_lossy(&stdout);
            assert_eq!(status, CloudAccessStatus::Offline);
            assert!(
                out.contains(expected_status),
                "expected {expected_status} in: {out}"
            );
            assert!(
                !out.contains("Couldn't check your access (no connection)."),
                "must not claim unreachable on {expected_status}: {out}"
            );
        }

        // Genuine connection refusal (no HTTP status) keeps the unreachable message.
        let closed_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let closed_addr = closed_listener.local_addr().unwrap();
        drop(closed_listener);

        let mut env = BTreeMap::new();
        env.insert(
            "PDD_ACCOUNTS_URL".to_owned(),
            format!("http://{closed_addr}"),
        );
        env.insert("GH_TOKEN".to_owned(), "gho_test_conn_refused".to_owned());
        let opts = RunCliOptions {
            cwd: std::path::Path::new("."),
            env: &env,
            package_root: None,
            current_bin: None,
            stdin_is_tty: true,
            stdout_is_tty: true,
            stderr_is_tty: true,
        };
        let mut stdin = Cursor::new(Vec::<u8>::new());
        let mut stdout = Vec::<u8>::new();
        let status = offer_from_setup_io(&opts, true, false, &mut stdin, &mut stdout);
        let out = String::from_utf8_lossy(&stdout);
        assert_eq!(status, CloudAccessStatus::Offline);
        assert!(
            out.contains("Couldn't check your access (no connection)."),
            "expected unreachable message on network error: {out}"
        );
    }

    #[test]
    fn status_command_errors_omit_self_referential_hint_and_include_http_status() {
        let http_404 = CloudAccountsError::new("HTTP 404", "http_404").with_status(404);
        let msg_404_status = service_error_message(&http_404, true);
        assert!(msg_404_status.contains("HTTP 404"), "{msg_404_status}");
        assert!(
            !msg_404_status.contains("pdd request-access --status"),
            "must not loop back to --status: {msg_404_status}"
        );

        let http_500 = CloudAccountsError::new("HTTP 500", "http_500").with_status(500);
        let msg_500_status = service_error_message(&http_500, true);
        assert!(msg_500_status.contains("HTTP 500"), "{msg_500_status}");
        assert!(
            !msg_500_status.contains("pdd request-access --status"),
            "must not loop back to --status: {msg_500_status}"
        );

        let net_err = CloudAccountsError::new("connection refused", "network_error");
        let msg_net_status = service_error_message(&net_err, true);
        assert!(!msg_net_status.contains("HTTP 0"), "{msg_net_status}");
        assert!(
            !msg_net_status.contains("pdd request-access --status"),
            "must not loop back to --status: {msg_net_status}"
        );

        // Non-status invocation still surfaces HTTP status and suggests --status.
        let msg_500_submit = service_error_message(&http_500, false);
        assert!(msg_500_submit.contains("HTTP 500"), "{msg_500_submit}");
        assert!(
            msg_500_submit.contains("pdd request-access --status"),
            "{msg_500_submit}"
        );

        // Auth errors keep the gh auth login guidance regardless of --status.
        let auth_401 = CloudAccountsError::new("Unauthorized", "unauthorized").with_status(401);
        assert!(service_error_message(&auth_401, true).contains("gh auth login"));
        assert!(setup_error_message(&auth_401, true).contains("gh auth login"));
    }
}
