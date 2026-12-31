// Prompt: prompts/cli/request-access.prompt.md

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
const MAX_EMAIL_PROMPT_ATTEMPTS: usize = 3;
const MAX_EMAIL_LEN: usize = 254;
const ENDPOINT: &str = "/v1/accounts/request-access";
const TERMS_URL: &str = "https://promptdriven.ai/terms-of-service";
const PRIVACY_URL: &str = "https://promptdriven.ai/privacy-policy";
const USE_CASES: [&str; 4] = ["personal", "business", "research", "enterprise"];
const MISSING_EMAIL_TIP: &str =
    "No contact email on file for approval notices. Add one with `pdd request-access --email you@example.com`.";
const EMAIL_SAVED_NOTICE: &str = "Contact email saved for approval notifications.";
const EMAIL_ALREADY_ON_FILE_NOTICE: &str =
    "A contact email is already on file for this pending request.";
const EMAIL_SERVER_UNSUPPORTED_NOTICE: &str =
    "This server did not report contact email support; update it at https://promptdriven.ai/access.";
const EMAIL_PROMPT: &str = "Contact email for approval notifications (Enter to skip): ";
const ERR_INVALID_EMAIL: &str = "Please provide a valid email address.";
const ERR_NOREPLY_EMAIL: &str =
    "Please provide a deliverable email address (not a GitHub noreply address).";
const SKIPPED: &str = "  • Skipped. Request access later with `pdd request-access`.";
const JOINED: [&str; 3] = [
    "  ✓ You're on the Prompt Interpreter waitlist. We review every request by hand and email you when you're in.",
    "    Check anytime with `pdd request-access --status`.",
    "    Say hi on Discord: https://discord.gg/Yp4RTh8bG7",
];
const JOINED_NO_EMAIL_HEAD: &str =
    "  ✓ You're on the Prompt Interpreter waitlist. We review every request by hand.";

struct SafeStdout;

impl Write for SafeStdout {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let text = String::from_utf8_lossy(buf);
        let _ = write_stdout_epipe_safe(&text);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        io::stdout().flush()
    }
}

struct SafeStderr;

impl Write for SafeStderr {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let text = String::from_utf8_lossy(buf);
        write_stderr_safe(&text);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        io::stderr().flush()
    }
}

fn line_io<W: Write>(stdout: &mut W, text: &str) {
    let _ = writeln!(stdout, "{text}");
}

fn fail_io<E: Write>(stderr: &mut E, text: &str, code: i32) -> i32 {
    let _ = writeln!(stderr, "{text}");
    code
}

fn is_ci_env(env: &BTreeMap<String, String>) -> bool {
    env.get("CI")
        .map(|value| value.trim())
        .is_some_and(|value| {
            !value.is_empty()
                && !value.eq_ignore_ascii_case("0")
                && !value.eq_ignore_ascii_case("false")
        })
}

pub(crate) fn validate_contact_email(raw: &str) -> Result<String, &'static str> {
    if raw.chars().any(|ch| ch.is_control()) {
        return Err(ERR_INVALID_EMAIL);
    }
    let trimmed = raw.trim();
    if trimmed.is_empty()
        || trimmed.len() > MAX_EMAIL_LEN
        || trimmed.contains("..")
        || trimmed.chars().any(|ch| ch.is_whitespace())
    {
        return Err(ERR_INVALID_EMAIL);
    }
    let mut parts = trimmed.split('@');
    let (Some(local), Some(domain), None) = (parts.next(), parts.next(), parts.next()) else {
        return Err(ERR_INVALID_EMAIL);
    };
    let local_bytes = local.as_bytes();
    if local_bytes.is_empty()
        || local_bytes.len() > 64
        || local_bytes[0] == b'.'
        || local_bytes[local_bytes.len() - 1] == b'.'
        || !local_bytes
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'+' | b'.' | b'-'))
    {
        return Err(ERR_INVALID_EMAIL);
    }
    let labels: Vec<&str> = domain.split('.').collect();
    if labels.len() < 2 {
        return Err(ERR_INVALID_EMAIL);
    }
    let tld = *labels.last().unwrap();
    if !(2..=63).contains(&tld.len()) || !tld.bytes().all(|b| b.is_ascii_alphabetic()) {
        return Err(ERR_INVALID_EMAIL);
    }
    for label in &labels[..labels.len() - 1] {
        let bytes = label.as_bytes();
        if bytes.is_empty()
            || bytes.len() > 63
            || !bytes[0].is_ascii_alphanumeric()
            || !bytes[bytes.len() - 1].is_ascii_alphanumeric()
            || !bytes
                .iter()
                .all(|b| b.is_ascii_alphanumeric() || *b == b'-')
        {
            return Err(ERR_INVALID_EMAIL);
        }
    }
    let normalized = trimmed.to_ascii_lowercase();
    if normalized.ends_with("@users.noreply.github.com")
        || normalized.ends_with("@noreply.github.com")
    {
        return Err(ERR_NOREPLY_EMAIL);
    }
    Ok(normalized)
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

fn prompt_optional_contact_email<R: BufRead, W: Write, E: Write>(
    stdin: &mut R,
    stdout: &mut W,
    stderr: &mut E,
) -> Option<String> {
    for _ in 0..MAX_EMAIL_PROMPT_ATTEMPTS {
        let Some(answer) = ask_reader(stdin, stdout, EMAIL_PROMPT) else {
            let _ = writeln!(stdout);
            return None;
        };
        if answer.is_empty() {
            return None;
        }
        match validate_contact_email(&answer) {
            Ok(normalized) => return Some(normalized),
            Err(message) => {
                let _ = writeln!(stderr, "{message}");
            }
        }
    }
    None
}

fn has_missing_contact_email(snapshot: &Value) -> bool {
    snapshot.get("has_contact_email").and_then(Value::as_bool) == Some(false)
}

fn content(snapshot: &Value, key: &str) -> String {
    snapshot[key]
        .as_str()
        .unwrap_or("")
        .chars()
        .filter(|character| !character.is_control())
        .collect()
}

#[cfg(test)]
fn show_lines(snapshot: &Value) -> Vec<String> {
    show_lines_with_notice(snapshot, None)
}

fn show_lines_with_notice(snapshot: &Value, extra_notice: Option<&str>) -> Vec<String> {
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
            "You can now run `pdd test` and `pdd <PROMPT.md|STORY|.>` (or open your coding agent to build and run in Prompt Space)."
                .to_owned(),
        ),
        "not_requested" => lines.push("Submit with `pdd request-access`.".to_owned()),
        "pending" => lines.push("Check later with `pdd request-access --status`.".to_owned()),
        _ => {}
    }
    if let Some(notice) = extra_notice {
        lines.push(notice.to_owned());
    }
    if state == "pending" && has_missing_contact_email(snapshot) {
        lines.push(MISSING_EMAIL_TIP.to_owned());
    }
    lines
}

fn render_output<W: Write>(
    snapshot: &Value,
    json_output: bool,
    extra_notice: Option<&str>,
    stdout: &mut W,
) {
    if json_output {
        if let Ok(serialized) = serde_json::to_string(snapshot) {
            line_io(stdout, &serialized);
        }
        return;
    }
    for text in show_lines_with_notice(snapshot, extra_notice) {
        line_io(stdout, &text);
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

fn service_error_io<E: Write>(error: CloudAccountsError, status_only: bool, stderr: &mut E) -> i32 {
    fail_io(stderr, &service_error_message(&error, status_only), 1)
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
    let stdin = io::stdin();
    let mut stdin_lock = stdin.lock();
    let mut stdout = SafeStdout;
    let mut stderr = SafeStderr;
    run_with_io(options, opts, &mut stdin_lock, &mut stdout, &mut stderr)
}

fn run_with_io<R: BufRead, W: Write, E: Write>(
    options: &BTreeMap<String, OptionValue>,
    opts: &RunCliOptions<'_>,
    stdin: &mut R,
    stdout: &mut W,
    stderr: &mut E,
) -> i32 {
    let status_only = options.contains_key("--status");
    let wait = options.contains_key("--wait");
    let accept = options.contains_key("--accept-terms");
    let json_output = options.contains_key("--json");
    let mut use_case = options
        .get("--use-case")
        .and_then(OptionValue::as_str)
        .map(str::to_owned);
    let raw_email = options.get("--email").and_then(OptionValue::as_str);
    let read_only = status_only || wait;
    let can_prompt =
        opts.stdin_is_tty && opts.stdout_is_tty && !json_output && !is_ci_env(opts.env);

    if (status_only && wait) || (read_only && (accept || use_case.is_some() || raw_email.is_some()))
    {
        return fail_io(
            stderr,
            "Use --status or --wait separately from submission flags.",
            2,
        );
    }
    let normalized_email = match raw_email {
        Some(raw) => match validate_contact_email(raw) {
            Ok(normalized) => Some(normalized),
            Err(message) => return fail_io(stderr, message, 2),
        },
        None => None,
    };
    if use_case
        .as_deref()
        .is_some_and(|value| !USE_CASES.contains(&value))
    {
        return fail_io(
            stderr,
            "Choose personal, business, research, or enterprise.",
            2,
        );
    }
    if !read_only
        && !can_prompt
        && (!accept || use_case.is_none())
        && (normalized_email.is_none() || accept || use_case.is_some())
    {
        return fail_io(
            stderr,
            "Noninteractive submission requires --accept-terms and --use-case.",
            2,
        );
    }
    let request_timeout = Duration::from_secs(65);
    let mut snapshot = match send(opts, "GET", None, request_timeout) {
        Ok(snapshot) => snapshot,
        Err(error) => return service_error_io(error, status_only, stderr),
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
                return fail_io(
                    stderr,
                    "Timed out while access was pending. Check with `pdd request-access --status`.",
                    1,
                );
            }
            snapshot = match send(opts, "GET", None, remaining.min(request_timeout)) {
                Ok(snapshot) => snapshot,
                Err(error) => return service_error_io(error, false, stderr),
            };
        }
        render_output(&snapshot, json_output, None, stdout);
        return i32::from(snapshot["status"] != "approved");
    }
    if status_only || snapshot["status"] == "approved" {
        render_output(&snapshot, json_output, None, stdout);
        return 0;
    }
    if snapshot["status"] == "pending" {
        let has_contact_opt = snapshot.get("has_contact_email").and_then(Value::as_bool);
        let missing_contact = has_contact_opt == Some(false);
        if let Some(email) = normalized_email.as_deref() {
            return match has_contact_opt {
                Some(false) => {
                    let body = json!({ "contact_email": email });
                    match send(opts, "POST", Some(&body), request_timeout) {
                        Ok(updated) => {
                            let notice =
                                (updated.get("has_contact_email").and_then(Value::as_bool)
                                    == Some(true))
                                .then_some(EMAIL_SAVED_NOTICE);
                            render_output(&updated, json_output, notice, stdout);
                            0
                        }
                        Err(error) => service_error_io(error, false, stderr),
                    }
                }
                Some(true) => {
                    render_output(
                        &snapshot,
                        json_output,
                        Some(EMAIL_ALREADY_ON_FILE_NOTICE),
                        stdout,
                    );
                    0
                }
                None => {
                    render_output(
                        &snapshot,
                        json_output,
                        Some(EMAIL_SERVER_UNSUPPORTED_NOTICE),
                        stdout,
                    );
                    0
                }
            };
        }
        if missing_contact && can_prompt {
            if let Some(email) = prompt_optional_contact_email(stdin, stdout, stderr) {
                let body = json!({ "contact_email": email });
                return match send(opts, "POST", Some(&body), request_timeout) {
                    Ok(updated) => {
                        let notice = (updated.get("has_contact_email").and_then(Value::as_bool)
                            == Some(true))
                        .then_some(EMAIL_SAVED_NOTICE);
                        render_output(&updated, json_output, notice, stdout);
                        0
                    }
                    Err(error) => service_error_io(error, false, stderr),
                };
            }
        }
        render_output(&snapshot, json_output, None, stdout);
        return 0;
    }
    if !matches!(
        snapshot["status"].as_str(),
        Some("not_requested" | "rejected")
    ) {
        render_output(&snapshot, json_output, None, stdout);
        return 0;
    }
    if !can_prompt && (!accept || use_case.is_none()) {
        return fail_io(
            stderr,
            "Noninteractive submission requires --accept-terms and --use-case.",
            2,
        );
    }

    let mut project = None;
    let version = content(&snapshot, "current_terms_version");
    if can_prompt && (!accept || use_case.is_none()) {
        line_io(
            stdout,
            &format!(
                "Signed in to GitHub as @{}.",
                content(&snapshot, "github_login"),
            ),
        );
        if use_case.is_none() {
            use_case = ask_reader(
                stdin,
                stdout,
                "Intended use case [personal/business/research/enterprise]? ",
            );
        }
        if !use_case
            .as_deref()
            .is_some_and(|value| USE_CASES.contains(&value))
        {
            return fail_io(
                stderr,
                "Choose personal, business, research, or enterprise.",
                1,
            );
        }
        project = ask_reader(stdin, stdout, "What will you build? (optional) ");
        if project.is_none() {
            return fail_io(stderr, "Request canceled.", 1);
        }
        line_io(
            stdout,
            &format!("Terms of Service ({version}): {TERMS_URL}"),
        );
        line_io(stdout, &format!("Privacy Policy: {PRIVACY_URL}"));
        if !accept
            && !matches!(
                ask_reader(stdin, stdout, "Accept? [y/N] ")
                    .map(|value| value.to_ascii_lowercase())
                    .as_deref(),
                Some("y" | "yes")
            )
        {
            return fail_io(stderr, "Terms acceptance is required to request access.", 1);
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
    if let Some(ref email) = normalized_email {
        body["contact_email"] = json!(email);
    }
    let mut created = match send(opts, "POST", Some(&body), request_timeout) {
        Ok(snapshot) => snapshot,
        Err(error) => return service_error_io(error, false, stderr),
    };
    let mut extra_notice = None;
    if normalized_email.is_none()
        && can_prompt
        && created["status"] == "pending"
        && has_missing_contact_email(&created)
    {
        if let Some(email) = prompt_optional_contact_email(stdin, stdout, stderr) {
            let followup = json!({ "contact_email": email });
            match send(opts, "POST", Some(&followup), request_timeout) {
                Ok(updated) => {
                    if updated.get("has_contact_email").and_then(Value::as_bool) == Some(true) {
                        extra_notice = Some(EMAIL_SAVED_NOTICE);
                    }
                    created = updated;
                }
                Err(error) => {
                    render_output(&created, json_output, None, stdout);
                    return service_error_io(error, false, stderr);
                }
            }
        }
    }
    render_output(&created, json_output, extra_notice, stdout);
    0
}

/// Lines `pdd setup` prints for an existing application; `None` when no request exists.
pub(crate) fn setup_status_lines(snapshot: &Value) -> Option<Vec<String>> {
    match snapshot["status"].as_str()? {
        "approved" => Some(vec!["  ✓ Prompt Interpreter access active.".to_owned()]),
        "pending" => {
            let mut lines = vec![
                "  • Prompt Interpreter access: pending review. Check anytime with `pdd request-access --status`."
                    .to_owned(),
            ];
            if has_missing_contact_email(snapshot) {
                lines.push(format!("    {MISSING_EMAIL_TIP}"));
            }
            Some(lines)
        }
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
        if has_missing_contact_email(&result) {
            let _ = writeln!(stdout, "{JOINED_NO_EMAIL_HEAD}");
            let _ = writeln!(stdout, "    {MISSING_EMAIL_TIP}");
            for text in &JOINED[1..] {
                let _ = writeln!(stdout, "{text}");
            }
        } else {
            for text in JOINED {
                let _ = writeln!(stdout, "{text}");
            }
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
                "You can now run `pdd test` and `pdd <PROMPT.md|STORY|.>` (or open your coding agent to build and run in Prompt Space)."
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

    #[test]
    fn validate_contact_email_accepts_deliverable_and_rejects_malformed_or_noreply() {
        assert_eq!(
            validate_contact_email(" Alice+Work@Example.ORG "),
            Ok("alice+work@example.org".to_owned())
        );
        assert_eq!(
            validate_contact_email("dev.user-1@sub.domain.co"),
            Ok("dev.user-1@sub.domain.co".to_owned())
        );
        for noreply in [
            "42+alice@users.noreply.github.com",
            "ALICE@USERS.NOREPLY.GITHUB.COM",
            "bot@noreply.github.com",
        ] {
            let err = validate_contact_email(noreply).unwrap_err();
            assert!(err.contains("noreply"), "{noreply}: {err}");
        }
        let too_long = format!("{}@example.com", "a".repeat(250));
        let long_local = format!("{}@example.com", "a".repeat(65));
        let long_label = format!("alice@{}.com", "b".repeat(64));
        for malformed in [
            "",
            "   ",
            "not-an-email",
            ".alice@example.com",
            "alice.@example.com",
            ".@example.com",
            "a..b@example.com",
            "user@localhost",
            "user@-bad.com",
            "user@bad-.com",
            "user@domain.c",
            "user name@example.com",
            "user@example.com\n",
            &long_local,
            &long_label,
            &too_long,
        ] {
            let err = validate_contact_email(malformed).unwrap_err();
            assert!(err.contains("valid email"), "{malformed:?}: {err}");
        }
    }

    #[test]
    fn email_validation_and_conflicting_flags_exit_2_before_network() {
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
        for (options, expected_stderr) in [
            (
                BTreeMap::from([
                    ("--status".to_owned(), OptionValue::Flag),
                    (
                        "--email".to_owned(),
                        OptionValue::Text("alice@example.org".to_owned()),
                    ),
                ]),
                "--status",
            ),
            (
                BTreeMap::from([
                    ("--wait".to_owned(), OptionValue::Flag),
                    (
                        "--email".to_owned(),
                        OptionValue::Text("alice@example.org".to_owned()),
                    ),
                ]),
                "--wait",
            ),
            (
                BTreeMap::from([
                    ("--accept-terms".to_owned(), OptionValue::Flag),
                    (
                        "--use-case".to_owned(),
                        OptionValue::Text("personal".to_owned()),
                    ),
                    (
                        "--email".to_owned(),
                        OptionValue::Text("42+alice@users.noreply.github.com".to_owned()),
                    ),
                ]),
                "noreply",
            ),
            (
                BTreeMap::from([
                    ("--accept-terms".to_owned(), OptionValue::Flag),
                    (
                        "--use-case".to_owned(),
                        OptionValue::Text("personal".to_owned()),
                    ),
                    (
                        "--email".to_owned(),
                        OptionValue::Text("not-an-email".to_owned()),
                    ),
                ]),
                "valid email",
            ),
            (
                BTreeMap::from([
                    ("--accept-terms".to_owned(), OptionValue::Flag),
                    (
                        "--email".to_owned(),
                        OptionValue::Text("alice@example.org".to_owned()),
                    ),
                ]),
                "--use-case",
            ),
            (
                BTreeMap::from([
                    (
                        "--use-case".to_owned(),
                        OptionValue::Text("personal".to_owned()),
                    ),
                    (
                        "--email".to_owned(),
                        OptionValue::Text("alice@example.org".to_owned()),
                    ),
                ]),
                "--accept-terms",
            ),
        ] {
            let mut stdin = io::Cursor::new(Vec::<u8>::new());
            let mut stdout = Vec::<u8>::new();
            let mut stderr = Vec::<u8>::new();
            let code = run_with_io(&options, &opts, &mut stdin, &mut stdout, &mut stderr);
            assert_eq!(code, 2);
            assert!(stdout.is_empty(), "stdout must stay empty on exit 2");
            let err = String::from_utf8_lossy(&stderr);
            assert!(err.contains(expected_stderr), "stderr was: {err}");
        }
    }

    type RecordedRequests = std::sync::Arc<std::sync::Mutex<Vec<(String, String)>>>;

    fn spawn_scripted_server(
        responses: Vec<(&'static str, &'static str)>,
    ) -> (
        std::net::SocketAddr,
        RecordedRequests,
        std::thread::JoinHandle<()>,
    ) {
        use std::io::{Read, Write};
        use std::net::TcpListener;
        use std::sync::{Arc, Mutex};

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let seen = Arc::new(Mutex::new(Vec::<(String, String)>::new()));
        let seen_srv = Arc::clone(&seen);
        let handle = std::thread::spawn(move || {
            for (status_line, body) in responses {
                let (mut stream, _) = listener.accept().unwrap();
                let mut raw = Vec::new();
                let mut buf = [0u8; 4096];
                let mut header_end = None;
                let mut content_len = 0usize;
                loop {
                    let n = stream.read(&mut buf).unwrap_or(0);
                    if n == 0 {
                        break;
                    }
                    raw.extend_from_slice(&buf[..n]);
                    if header_end.is_none() {
                        if let Some(pos) = raw.windows(4).position(|w| w == b"\r\n\r\n") {
                            header_end = Some(pos + 4);
                            let headers = String::from_utf8_lossy(&raw[..pos]);
                            for line in headers.lines() {
                                if let Some((k, v)) = line.split_once(':') {
                                    if k.eq_ignore_ascii_case("content-length") {
                                        content_len = v.trim().parse().unwrap_or(0);
                                    }
                                }
                            }
                        }
                    }
                    if let Some(start) = header_end {
                        if raw.len() >= start + content_len {
                            break;
                        }
                    }
                }
                let start = header_end.unwrap_or(raw.len());
                let head = String::from_utf8_lossy(&raw[..start]);
                let method = head.split_whitespace().next().unwrap_or("").to_owned();
                let req_body = String::from_utf8_lossy(&raw[start..]).into_owned();
                seen_srv.lock().unwrap().push((method, req_body));
                let resp = format!(
                    "HTTP/1.1 {status_line}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                    body.len()
                );
                let _ = stream.write_all(resp.as_bytes());
            }
        });
        (addr, seen, handle)
    }

    #[test]
    fn email_flag_submits_lowercased_contact_email_in_post_body() {
        let (addr, seen, handle) = spawn_scripted_server(vec![
            (
                "200 OK",
                r#"{"status":"not_requested","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
            ),
            (
                "201 Created",
                r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":true}"#,
            ),
        ]);
        let env = BTreeMap::from([
            ("PDD_ACCOUNTS_URL".to_owned(), format!("http://{addr}")),
            ("GH_TOKEN".to_owned(), "gho_test_email".to_owned()),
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
        let options = BTreeMap::from([
            ("--accept-terms".to_owned(), OptionValue::Flag),
            (
                "--use-case".to_owned(),
                OptionValue::Text("personal".to_owned()),
            ),
            (
                "--email".to_owned(),
                OptionValue::Text("Alice@Example.org".to_owned()),
            ),
        ]);
        let mut stdin = io::Cursor::new(Vec::<u8>::new());
        let mut stdout = Vec::<u8>::new();
        let mut stderr = Vec::<u8>::new();
        let code = run_with_io(&options, &opts, &mut stdin, &mut stdout, &mut stderr);
        handle.join().unwrap();
        assert_eq!(code, 0, "stderr: {}", String::from_utf8_lossy(&stderr));
        let out = String::from_utf8_lossy(&stdout);
        assert!(out.contains("Status: pending review"), "{out}");
        assert!(!out.contains("No contact email on file"), "{out}");
        let reqs = seen.lock().unwrap();
        assert_eq!(reqs.len(), 2);
        assert_eq!(reqs[0].0, "GET");
        assert_eq!(reqs[1].0, "POST");
        let parsed: Value = serde_json::from_str(&reqs[1].1).unwrap();
        assert_eq!(parsed["contact_email"], "alice@example.org");
        assert_eq!(parsed["use_case"], "personal");
        assert_eq!(parsed["accept_terms"], true);
    }

    #[test]
    fn interactive_tty_prompts_for_missing_email_and_skips_cleanly_on_blank() {
        // 1. After submit returns has_contact_email: false, retry invalid then save valid email.
        let (addr, seen, handle) = spawn_scripted_server(vec![
            (
                "200 OK",
                r#"{"status":"not_requested","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
            ),
            (
                "201 Created",
                r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
            ),
            (
                "200 OK",
                r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":true}"#,
            ),
        ]);
        let env = BTreeMap::from([
            ("PDD_ACCOUNTS_URL".to_owned(), format!("http://{addr}")),
            ("GH_TOKEN".to_owned(), "gho_test_tty".to_owned()),
        ]);
        let opts = RunCliOptions {
            cwd: std::path::Path::new("."),
            env: &env,
            package_root: None,
            current_bin: None,
            stdin_is_tty: true,
            stdout_is_tty: true,
            stderr_is_tty: true,
        };
        let options = BTreeMap::from([
            ("--accept-terms".to_owned(), OptionValue::Flag),
            (
                "--use-case".to_owned(),
                OptionValue::Text("personal".to_owned()),
            ),
        ]);
        let mut stdin = io::Cursor::new(b"42+a@users.noreply.github.com\nalice@example.org\n");
        let mut stdout = Vec::<u8>::new();
        let mut stderr = Vec::<u8>::new();
        let code = run_with_io(&options, &opts, &mut stdin, &mut stdout, &mut stderr);
        handle.join().unwrap();
        assert_eq!(code, 0);
        let out = String::from_utf8_lossy(&stdout);
        let err = String::from_utf8_lossy(&stderr);
        assert!(err.contains("noreply"), "{err}");
        assert!(out.contains("Contact email saved"), "{out}");
        let reqs = seen.lock().unwrap();
        assert_eq!(reqs.len(), 3);
        let followup: Value = serde_json::from_str(&reqs[2].1).unwrap();
        assert_eq!(followup, json!({ "contact_email": "alice@example.org" }));

        // 2. Pressing Enter on existing pending row skips cleanly without POST.
        let (addr2, seen2, handle2) = spawn_scripted_server(vec![(
            "200 OK",
            r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
        )]);
        let env2 = BTreeMap::from([
            ("PDD_ACCOUNTS_URL".to_owned(), format!("http://{addr2}")),
            ("GH_TOKEN".to_owned(), "gho_test_skip".to_owned()),
        ]);
        let opts2 = RunCliOptions {
            cwd: std::path::Path::new("."),
            env: &env2,
            package_root: None,
            current_bin: None,
            stdin_is_tty: true,
            stdout_is_tty: true,
            stderr_is_tty: true,
        };
        let mut stdin2 = io::Cursor::new(b"\n");
        let mut stdout2 = Vec::<u8>::new();
        let mut stderr2 = Vec::<u8>::new();
        let code2 = run_with_io(
            &BTreeMap::new(),
            &opts2,
            &mut stdin2,
            &mut stdout2,
            &mut stderr2,
        );
        handle2.join().unwrap();
        assert_eq!(code2, 0);
        assert!(stderr2.is_empty());
        let out2 = String::from_utf8_lossy(&stdout2);
        assert!(out2.contains("pdd request-access --email"), "{out2}");
        assert_eq!(seen2.lock().unwrap().len(), 1);
    }

    #[test]
    fn json_and_ci_modes_never_prompt_and_pending_email_flag_backfills() {
        // 1. --json on a TTY submit path (not --status) suppresses the interactive email prompt.
        let (addr, seen, handle) = spawn_scripted_server(vec![
            (
                "200 OK",
                r#"{"status":"not_requested","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
            ),
            (
                "201 Created",
                r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
            ),
        ]);
        let env = BTreeMap::from([
            ("PDD_ACCOUNTS_URL".to_owned(), format!("http://{addr}")),
            ("GH_TOKEN".to_owned(), "gho_test_json".to_owned()),
        ]);
        let opts = RunCliOptions {
            cwd: std::path::Path::new("."),
            env: &env,
            package_root: None,
            current_bin: None,
            stdin_is_tty: true,
            stdout_is_tty: true,
            stderr_is_tty: true,
        };
        let options = BTreeMap::from([
            ("--accept-terms".to_owned(), OptionValue::Flag),
            (
                "--use-case".to_owned(),
                OptionValue::Text("personal".to_owned()),
            ),
            ("--json".to_owned(), OptionValue::Flag),
        ]);
        let mut stdin = io::Cursor::new(b"should-never-be-read@example.org\n");
        let mut stdout = Vec::<u8>::new();
        let mut stderr = Vec::<u8>::new();
        let code = run_with_io(&options, &opts, &mut stdin, &mut stdout, &mut stderr);
        handle.join().unwrap();
        assert_eq!(code, 0);
        assert!(stderr.is_empty());
        assert_eq!(stdin.position(), 0, "--json must never read stdin");
        let parsed: Value = serde_json::from_slice(&stdout).unwrap();
        assert_eq!(parsed["status"], "pending");
        assert_eq!(parsed["has_contact_email"], false);
        assert_eq!(seen.lock().unwrap().len(), 2);

        // 2. CI=true on TTY never prompts and prints missing-email tip.
        let (addr_ci, seen_ci, handle_ci) = spawn_scripted_server(vec![
            (
                "200 OK",
                r#"{"status":"not_requested","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
            ),
            (
                "201 Created",
                r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
            ),
        ]);
        let env_ci = BTreeMap::from([
            ("PDD_ACCOUNTS_URL".to_owned(), format!("http://{addr_ci}")),
            ("GH_TOKEN".to_owned(), "gho_test_ci".to_owned()),
            ("CI".to_owned(), "true".to_owned()),
        ]);
        let opts_ci = RunCliOptions {
            cwd: std::path::Path::new("."),
            env: &env_ci,
            package_root: None,
            current_bin: None,
            stdin_is_tty: true,
            stdout_is_tty: true,
            stderr_is_tty: true,
        };
        let options_ci = BTreeMap::from([
            ("--accept-terms".to_owned(), OptionValue::Flag),
            (
                "--use-case".to_owned(),
                OptionValue::Text("personal".to_owned()),
            ),
        ]);
        let mut stdin_ci = io::Cursor::new(b"should-never-be-read@example.org\n");
        let mut stdout_ci = Vec::<u8>::new();
        let mut stderr_ci = Vec::<u8>::new();
        let code_ci = run_with_io(
            &options_ci,
            &opts_ci,
            &mut stdin_ci,
            &mut stdout_ci,
            &mut stderr_ci,
        );
        handle_ci.join().unwrap();
        assert_eq!(code_ci, 0);
        assert_eq!(stdin_ci.position(), 0, "CI=true must never read stdin");
        let out_ci = String::from_utf8_lossy(&stdout_ci);
        assert!(out_ci.contains("pdd request-access --email"), "{out_ci}");
        assert_eq!(seen_ci.lock().unwrap().len(), 2);

        // 3. Pending backfill via --email works non-interactively without --accept-terms.
        let (addr_bf, seen_bf, handle_bf) = spawn_scripted_server(vec![
            (
                "200 OK",
                r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
            ),
            (
                "200 OK",
                r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":true}"#,
            ),
        ]);
        let env_bf = BTreeMap::from([
            ("PDD_ACCOUNTS_URL".to_owned(), format!("http://{addr_bf}")),
            ("GH_TOKEN".to_owned(), "gho_test_bf".to_owned()),
        ]);
        let opts_bf = RunCliOptions {
            cwd: std::path::Path::new("."),
            env: &env_bf,
            package_root: None,
            current_bin: None,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stderr_is_tty: false,
        };
        let options_bf = BTreeMap::from([(
            "--email".to_owned(),
            OptionValue::Text("alice@example.org".to_owned()),
        )]);
        let mut stdin_bf = io::Cursor::new(Vec::<u8>::new());
        let mut stdout_bf = Vec::<u8>::new();
        let mut stderr_bf = Vec::<u8>::new();
        let code_bf = run_with_io(
            &options_bf,
            &opts_bf,
            &mut stdin_bf,
            &mut stdout_bf,
            &mut stderr_bf,
        );
        handle_bf.join().unwrap();
        assert_eq!(code_bf, 0);
        let out_bf = String::from_utf8_lossy(&stdout_bf);
        assert!(out_bf.contains("Contact email saved"), "{out_bf}");
        let reqs_bf = seen_bf.lock().unwrap();
        assert_eq!(reqs_bf.len(), 2);
        assert_eq!(
            serde_json::from_str::<Value>(&reqs_bf[1].1).unwrap(),
            json!({ "contact_email": "alice@example.org" })
        );

        // 4. Non-interactive --email on not_requested still requires --accept-terms & --use-case.
        let (addr_nr, seen_nr, handle_nr) = spawn_scripted_server(vec![(
            "200 OK",
            r#"{"status":"not_requested","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
        )]);
        let env_nr = BTreeMap::from([
            ("PDD_ACCOUNTS_URL".to_owned(), format!("http://{addr_nr}")),
            ("GH_TOKEN".to_owned(), "gho_test_nr".to_owned()),
        ]);
        let opts_nr = RunCliOptions {
            cwd: std::path::Path::new("."),
            env: &env_nr,
            package_root: None,
            current_bin: None,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stderr_is_tty: false,
        };
        let mut stdin_nr = io::Cursor::new(Vec::<u8>::new());
        let mut stdout_nr = Vec::<u8>::new();
        let mut stderr_nr = Vec::<u8>::new();
        let code_nr = run_with_io(
            &options_bf,
            &opts_nr,
            &mut stdin_nr,
            &mut stdout_nr,
            &mut stderr_nr,
        );
        handle_nr.join().unwrap();
        assert_eq!(code_nr, 2);
        assert!(stdout_nr.is_empty());
        assert!(String::from_utf8_lossy(&stderr_nr).contains("--accept-terms"));
        assert_eq!(seen_nr.lock().unwrap().len(), 1);
    }

    #[test]
    fn edge_cases_wait_json_retry_cap_eof_already_on_file_and_setup_tip() {
        // 1. --wait --json on approved returns JSON cleanly with exit 0.
        let (addr_w, seen_w, handle_w) = spawn_scripted_server(vec![(
            "200 OK",
            r#"{"status":"approved","current_terms_version":"2026-01","github_login":"alice","has_contact_email":true}"#,
        )]);
        let env_w = BTreeMap::from([
            ("PDD_ACCOUNTS_URL".to_owned(), format!("http://{addr_w}")),
            ("GH_TOKEN".to_owned(), "gho_test_wait".to_owned()),
        ]);
        let opts_w = RunCliOptions {
            cwd: std::path::Path::new("."),
            env: &env_w,
            package_root: None,
            current_bin: None,
            stdin_is_tty: true,
            stdout_is_tty: true,
            stderr_is_tty: true,
        };
        let mut out_w = Vec::new();
        let mut err_w = Vec::new();
        let code_w = run_with_io(
            &BTreeMap::from([
                ("--wait".to_owned(), OptionValue::Flag),
                ("--json".to_owned(), OptionValue::Flag),
            ]),
            &opts_w,
            &mut io::Cursor::new(Vec::<u8>::new()),
            &mut out_w,
            &mut err_w,
        );
        handle_w.join().unwrap();
        assert_eq!(code_w, 0);
        assert!(err_w.is_empty());
        assert_eq!(
            serde_json::from_slice::<Value>(&out_w).unwrap()["status"],
            "approved"
        );
        assert_eq!(seen_w.lock().unwrap().len(), 1);

        // 2. Explicit --email on pending row where has_contact_email is true prints explicit notice, zero POST.
        let (addr_ex, seen_ex, handle_ex) = spawn_scripted_server(vec![(
            "200 OK",
            r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":true}"#,
        )]);
        let env_ex = BTreeMap::from([
            ("PDD_ACCOUNTS_URL".to_owned(), format!("http://{addr_ex}")),
            ("GH_TOKEN".to_owned(), "gho_test_ex".to_owned()),
        ]);
        let opts_ex = RunCliOptions {
            cwd: std::path::Path::new("."),
            env: &env_ex,
            package_root: None,
            current_bin: None,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stderr_is_tty: false,
        };
        let mut out_ex = Vec::new();
        let mut err_ex = Vec::new();
        let code_ex = run_with_io(
            &BTreeMap::from([(
                "--email".to_owned(),
                OptionValue::Text("other@example.org".to_owned()),
            )]),
            &opts_ex,
            &mut io::Cursor::new(Vec::<u8>::new()),
            &mut out_ex,
            &mut err_ex,
        );
        handle_ex.join().unwrap();
        assert_eq!(code_ex, 0);
        assert!(String::from_utf8_lossy(&out_ex).contains("already on file"));
        assert_eq!(seen_ex.lock().unwrap().len(), 1);

        // 3. Exhausting 3 invalid interactive email attempts or EOF skips cleanly without POST.
        for (stdin_bytes, expect_newline_after_prompt) in
            [(&b"bad1\nbad2\nbad3\n"[..], false), (&b""[..], true)]
        {
            let (addr_i, seen_i, handle_i) = spawn_scripted_server(vec![(
                "200 OK",
                r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
            )]);
            let env_i = BTreeMap::from([
                ("PDD_ACCOUNTS_URL".to_owned(), format!("http://{addr_i}")),
                ("GH_TOKEN".to_owned(), "gho_test_cap".to_owned()),
            ]);
            let opts_i = RunCliOptions {
                cwd: std::path::Path::new("."),
                env: &env_i,
                package_root: None,
                current_bin: None,
                stdin_is_tty: true,
                stdout_is_tty: true,
                stderr_is_tty: true,
            };
            let mut out_i = Vec::new();
            let mut err_i = Vec::new();
            let code_i = run_with_io(
                &BTreeMap::new(),
                &opts_i,
                &mut io::Cursor::new(stdin_bytes),
                &mut out_i,
                &mut err_i,
            );
            handle_i.join().unwrap();
            assert_eq!(code_i, 0);
            let out_str = String::from_utf8_lossy(&out_i);
            assert!(out_str.contains("pdd request-access --email"), "{out_str}");
            if expect_newline_after_prompt {
                assert!(
                    out_str.contains(&format!("{EMAIL_PROMPT}\nStatus:")),
                    "{out_str}"
                );
            }
            assert_eq!(seen_i.lock().unwrap().len(), 1);
        }

        // 4. Rejected resubmission with --email forwards contact_email in POST body.
        let (addr_rej, seen_rej, handle_rej) = spawn_scripted_server(vec![
            (
                "200 OK",
                r#"{"status":"rejected","rejection_reason":"More detail","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
            ),
            (
                "200 OK",
                r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":true}"#,
            ),
        ]);
        let env_rej = BTreeMap::from([
            ("PDD_ACCOUNTS_URL".to_owned(), format!("http://{addr_rej}")),
            ("GH_TOKEN".to_owned(), "gho_test_rej".to_owned()),
        ]);
        let opts_rej = RunCliOptions {
            cwd: std::path::Path::new("."),
            env: &env_rej,
            package_root: None,
            current_bin: None,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stderr_is_tty: false,
        };
        let mut out_rej = Vec::new();
        let mut err_rej = Vec::new();
        let code_rej = run_with_io(
            &BTreeMap::from([
                ("--accept-terms".to_owned(), OptionValue::Flag),
                (
                    "--use-case".to_owned(),
                    OptionValue::Text("business".to_owned()),
                ),
                (
                    "--email".to_owned(),
                    OptionValue::Text("alice@example.org".to_owned()),
                ),
            ]),
            &opts_rej,
            &mut io::Cursor::new(Vec::<u8>::new()),
            &mut out_rej,
            &mut err_rej,
        );
        handle_rej.join().unwrap();
        assert_eq!(code_rej, 0);
        let reqs_rej = seen_rej.lock().unwrap();
        assert_eq!(reqs_rej.len(), 2);
        assert_eq!(
            serde_json::from_str::<Value>(&reqs_rej[1].1).unwrap()["contact_email"],
            "alice@example.org"
        );

        // 5. setup_status_lines and offer_io both emit missing-email tip without contradicting text.
        let pending_missing =
            setup_status_lines(&json!({ "status": "pending", "has_contact_email": false }))
                .unwrap();
        assert_eq!(pending_missing.len(), 2);
        assert!(pending_missing[1].contains("pdd request-access --email"));

        let (addr_s, _, handle_s) = spawn_scripted_server(vec![
            (
                "200 OK",
                r#"{"status":"not_requested","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
            ),
            (
                "201 Created",
                r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
            ),
        ]);
        let env_s = BTreeMap::from([
            ("PDD_ACCOUNTS_URL".to_owned(), format!("http://{addr_s}")),
            ("GH_TOKEN".to_owned(), "gho_test_setup_tip".to_owned()),
        ]);
        let opts_s = RunCliOptions {
            cwd: std::path::Path::new("."),
            env: &env_s,
            package_root: None,
            current_bin: None,
            stdin_is_tty: true,
            stdout_is_tty: true,
            stderr_is_tty: true,
        };
        let mut out_s = Vec::new();
        let st = offer_from_setup_io(
            &opts_s,
            true,
            false,
            &mut io::Cursor::new(b"y\n"),
            &mut out_s,
        );
        handle_s.join().unwrap();
        assert_eq!(st, CloudAccessStatus::Pending);
        let out_s_str = String::from_utf8_lossy(&out_s);
        assert!(
            out_s_str.contains("pdd request-access --email"),
            "{out_s_str}"
        );
        assert!(
            !out_s_str.contains("and email you when you're in"),
            "must not promise email when has_contact_email is false: {out_s_str}"
        );
    }
}
