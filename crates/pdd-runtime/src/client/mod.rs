//! Runtime authentication, origin validation, interpreter account selection, and state-dir utilities.

pub mod auth;
pub mod interpreter_account;

pub use interpreter_account::{
    resolve_interpreter_account_from_env, validate_interpreter_account, InterpreterAccountError,
    INTERPRETER_ACCOUNT_ENV, INTERPRETER_ACCOUNT_HEADER, INVALID_INTERPRETER_ACCOUNT_MESSAGE,
};
