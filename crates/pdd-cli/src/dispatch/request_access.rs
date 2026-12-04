// Prompt: prompts/cli/request-access.prompt.md

use super::RunCliOptions;
use crate::parser::OptionValue;
use pdd_accounts::cloud::client::{cloud_accounts_request, CloudRequestOptions};
use pdd_accounts::core::types::CloudAccountsError;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::{self, Write};
use std::time::{Duration, Instant};

const ENDPOINT: &str = "/v1/accounts/request-access";
const TERMS_URL: &str = "https://promptdriven.ai/terms-of-service";
const USE_CASES: [&str; 4] = ["personal", "business", "research", "enterprise"];

fn line(text: &str) {
    let _ = write_stdout_epipe_safe(&format!("{text}\n"));
}

fn fail(text: &str, code: i32) -> i32 {
    write_stderr_safe(&format!("{text}\n"));
    code
}

fn ask(question: &str) -> Option<String> {
    let _ = write_stdout_epipe_safe(question);
    let _ = io::stdout().flush();
    let mut response = String::new();
    (io::stdin().read_line(&mut response).ok()? != 0).then(|| response.trim().to_owned())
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
        "approved" => line("You can now run pdd test and direct prompt execution."),
        "not_requested" => line("Submit with pdd request-access."),
        "pending" => line("Check later with pdd request-access --status."),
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
        (401, _) | (_, "missing_auth_token") => "Sign in with gh auth login and try again.",
        (_, "terms_version_changed") => {
            "Terms changed. Review the current Terms and run pdd request-access again."
        }
        (_, "account_suspended") => "This account is suspended. Contact PDD support.",
        (_, "identity_conflict") => {
            "Your GitHub identity has conflicting access records. Contact PDD support."
        }
        _ => "PDD Cloud could not complete this request. Check with pdd request-access --status.",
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
    let request_timeout = Duration::from_secs(20);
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
                    "Timed out while access was pending. Check with pdd request-access --status.",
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
    if status_only || snapshot["status"] != "not_requested" {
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
            use_case = ask("Intended use case [personal/business/research/enterprise]? ");
        }
        if !use_case
            .as_deref()
            .is_some_and(|value| USE_CASES.contains(&value))
        {
            return fail("Choose personal, business, research, or enterprise.", 1);
        }
        project = ask("What will you build? (optional) ");
        if project.is_none() {
            return fail("Request canceled.", 1);
        }
        line(&format!("Terms of Service ({version}): {TERMS_URL}"));
        if !accept
            && !matches!(
                ask("Accept? [y/N] ")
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

#[cfg(test)]
mod tests {
    use super::*;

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
}
