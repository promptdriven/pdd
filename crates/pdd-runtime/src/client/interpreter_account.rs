// Prompt: prompts/cli/runtime-seam.prompt.md

//! Validation and helpers for selecting a private Codex account for hosted
//! Prompt Interpreter runs (`--account LABEL` / `PDD_INTERPRETER_ACCOUNT`).

use reqwest::header::HeaderValue;
use std::collections::BTreeMap;

pub const INTERPRETER_ACCOUNT_ENV: &str = "PDD_INTERPRETER_ACCOUNT";
pub const INTERPRETER_ACCOUNT_HEADER: &str = "X-PDD-Interpreter-Account";
pub const INVALID_INTERPRETER_ACCOUNT_MESSAGE: &str =
    "Provide a nonblank account label with --account or PDD_INTERPRETER_ACCOUNT.";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InterpreterAccountError {
    exit_code: i32,
    code: &'static str,
    message: String,
}

impl InterpreterAccountError {
    pub fn new(exit_code: i32, code: &'static str, message: impl Into<String>) -> Self {
        Self {
            exit_code,
            code,
            message: message.into(),
        }
    }

    pub fn exit_code(&self) -> i32 {
        self.exit_code
    }

    pub fn code(&self) -> &'static str {
        self.code
    }

    pub fn message(&self) -> &str {
        &self.message
    }
}

pub fn validate_interpreter_account(label: &str) -> Result<HeaderValue, InterpreterAccountError> {
    let label = label.trim();
    let invalid = || {
        InterpreterAccountError::new(
            2,
            "invalid-interpreter-account",
            INVALID_INTERPRETER_ACCOUNT_MESSAGE,
        )
    };
    if label.is_empty() {
        return Err(invalid());
    }
    HeaderValue::from_str(label).map_err(|_| invalid())
}

pub fn resolve_interpreter_account_from_env(
    env: &BTreeMap<String, String>,
) -> Result<Option<String>, InterpreterAccountError> {
    let Some(raw) = env.get(INTERPRETER_ACCOUNT_ENV) else {
        return Ok(None);
    };
    let header = validate_interpreter_account(raw)?;
    let normalized = header
        .to_str()
        .map(str::to_string)
        .unwrap_or_else(|_| raw.trim().to_string());
    Ok(Some(normalized))
}
