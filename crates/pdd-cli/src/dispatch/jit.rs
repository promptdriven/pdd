// Prompt: prompts/cli/client-jit-cli.prompt.md

//! Dispatch for the opt-in Client JIT routes (`pdd jit ...`, `pdd test --jit`).
//! Argument guards run before any Node lookup.

use crate::dispatch::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_infra::subprocess::write_stderr_safe;
use pdd_runtime::jit::{run_jit, JitCommand, JitRequest, JitRunOptions};

pub(crate) const JIT_TEST_ONLY_MESSAGE: &str =
    "pdd test --jit accepts only STORY operands, --offline and --json.";
pub(crate) const OFFLINE_WITHOUT_JIT_MESSAGE: &str = "Use --offline only with pdd test --jit.";
pub(crate) const JIT_BOTH_FLAGS_MESSAGE: &str = "Use either --jit or --no-jit, not both.";
pub(crate) const JIT_INVALIDATE_MESSAGE: &str =
    "Name one PROMPT or pass --all: pdd jit invalidate [PROMPT] [--all] [--json].";
pub(crate) const JIT_INVALID_MODEL_MESSAGE: &str =
    "--model must be a safe compiler model identifier (no leading \"-\", whitespace, control characters, paths, or secrets).";
pub(crate) const JIT_INVALID_EFFORT_MESSAGE: &str =
    "--effort must be a safe compiler effort identifier (no leading \"-\", whitespace, or control characters).";

fn looks_like_secret_token(value: &str) -> bool {
    let lower = value.to_ascii_lowercase();
    [
        "sk-",
        "ghp_",
        "gho_",
        "ghu_",
        "github_pat_",
        "aiza",
        "akia",
        "xoxb-",
        "xoxp-",
        "xoxa-",
        "xoxr-",
        "xoxs-",
        "bearer",
    ]
    .iter()
    .any(|prefix| lower.starts_with(prefix))
}

fn has_windows_drive_prefix(value: &str) -> bool {
    let b = value.as_bytes();
    b.len() >= 3 && b[0].is_ascii_alphabetic() && b[1] == b':' && matches!(b[2], b'/' | b'\\')
}

fn valid_compiler_model(value: &str) -> bool {
    if value.is_empty() || value.len() > 128 || value.eq_ignore_ascii_case("unknown") {
        return false;
    }
    let bytes = value.as_bytes();
    if !bytes[0].is_ascii_alphanumeric() || has_windows_drive_prefix(value) {
        return false;
    }
    if !bytes
        .iter()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b':' | b'@' | b'/' | b'-'))
    {
        return false;
    }
    if value.ends_with('/')
        || value.contains("..")
        || value.contains("//")
        || value.contains("://")
        || value.contains("/home/")
        || value.contains("/Users/")
        || value.contains("/tmp/")
        || value.contains("/var/")
        || value.contains("/etc/")
        || looks_like_secret_token(value)
    {
        return false;
    }
    true
}

fn valid_compiler_effort(value: &str) -> bool {
    if value.is_empty()
        || value.len() > 64
        || value.eq_ignore_ascii_case("unknown")
        || looks_like_secret_token(value)
    {
        return false;
    }
    let bytes = value.as_bytes();
    bytes[0].is_ascii_alphanumeric()
        && bytes
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
}

fn has_flag(plan: &ParsedPlan, name: &str) -> bool {
    plan.options.get(name).is_some_and(OptionValue::is_flag)
}

fn push_text(args: &mut Vec<String>, plan: &ParsedPlan, name: &str) {
    if let Some(value) = plan.options.get(name).and_then(OptionValue::as_str) {
        args.push(name.to_string());
        args.push(value.to_string());
    }
}

fn push_flag(args: &mut Vec<String>, plan: &ParsedPlan, name: &str) {
    if has_flag(plan, name) {
        args.push(name.to_string());
    }
}

/// Build the bridge request for a parsed `pdd jit ...` or `pdd test --jit` plan.
/// `Err` carries a usage message (exit 2).
pub fn jit_request_for_plan(plan: &ParsedPlan) -> Result<JitRequest, &'static str> {
    let json = has_flag(plan, "--json");
    let mut offline = false;
    let mut args: Vec<String> = Vec::new();
    let command = match plan.command_id.as_str() {
        "jit.status" => JitCommand::Status,
        "jit.compile" => {
            if let Some(model) = plan.options.get("--model").and_then(OptionValue::as_str) {
                if !valid_compiler_model(model) {
                    return Err(JIT_INVALID_MODEL_MESSAGE);
                }
            }
            if let Some(effort) = plan.options.get("--effort").and_then(OptionValue::as_str) {
                if !valid_compiler_effort(effort) {
                    return Err(JIT_INVALID_EFFORT_MESSAGE);
                }
            }
            args.extend(plan.operands.iter().cloned());
            push_text(&mut args, plan, "--operation");
            push_flag(&mut args, plan, "--force");
            push_text(&mut args, plan, "--provider");
            push_text(&mut args, plan, "--model");
            push_text(&mut args, plan, "--effort");
            push_flag(&mut args, plan, "--strict-compiler");
            JitCommand::Compile
        }
        "jit.invalidate" => {
            let all = has_flag(plan, "--all");
            if all == !plan.operands.is_empty() {
                return Err(JIT_INVALIDATE_MESSAGE);
            }
            args.extend(plan.operands.iter().cloned());
            push_flag(&mut args, plan, "--all");
            JitCommand::Invalidate
        }
        "check" => {
            if has_flag(plan, "--no-jit") {
                return Err(JIT_BOTH_FLAGS_MESSAGE);
            }
            if has_flag(plan, "--mock") {
                return Err("--mock cannot be combined with --jit, --target code, --target both, or --blind-build. Run pdd test --help.");
            }
            if plan
                .options
                .keys()
                .any(|k| !matches!(k.as_str(), "--jit" | "--offline" | "--json"))
            {
                return Err(JIT_TEST_ONLY_MESSAGE);
            }
            args.extend(plan.operands.iter().cloned());
            offline = has_flag(plan, "--offline");
            push_flag(&mut args, plan, "--offline");
            JitCommand::Test
        }
        _ => return Err("Unsupported Client JIT command. Run pdd jit --help."),
    };
    if json {
        args.push("--json".to_string());
    }
    Ok(JitRequest {
        command,
        args,
        json,
        offline,
    })
}

/// Plain `pdd test` (no `--jit`) refuses `--offline`; `None` lets the ordinary Check run.
pub(crate) fn refuse_offline_without_jit(plan: &ParsedPlan) -> Option<i32> {
    if plan.options.contains_key("--offline") {
        write_stderr_safe(&format!("{OFFLINE_WITHOUT_JIT_MESSAGE}\n"));
        return Some(2);
    }
    None
}

pub(crate) fn dispatch_jit(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let request = match jit_request_for_plan(plan) {
        Ok(req) => req,
        Err(msg) => {
            write_stderr_safe(&format!("{msg}\n"));
            return 2;
        }
    };
    if matches!(request.command, JitCommand::Test) {
        if let Err(code) = check_fixture_indices(opts.cwd, &plan.operands, request.json) {
            return code;
        }
    }
    if plan.local == "runtime-check" {
        if let Some(code) = super::code_jit::dispatch(plan, opts, None) {
            return code;
        }
    }
    let run_opts = JitRunOptions {
        cwd: opts.cwd,
        env: opts.env,
        package_root: opts.package_root,
        current_exe: opts.current_bin,
    };
    run_jit(&request, &run_opts)
}

fn emit_jit_preflight_error(
    json: bool,
    exit_code: i32,
    path: &str,
    code: &str,
    section: &str,
    message: &str,
) -> i32 {
    use pdd_infra::subprocess::write_stdout_epipe_safe;

    if json {
        let payload = serde_json::json!({
            "exit_code": exit_code,
            "ok": false,
            "rows": [],
            "problems": [{
                "path": path,
                "code": code,
                "section": section,
                "message": message,
            }],
        });
        let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
    } else {
        write_stderr_safe(&format!("{message}\n"));
    }
    exit_code
}

fn check_fixture_indices(cwd: &std::path::Path, words: &[String], json: bool) -> Result<(), i32> {
    use pdd_core::discovery::{
        discover_project_with_files_and_runtime_policy, discover_project_with_runtime_policy,
        scenario_cmds::normalize_selection_words, select_tests,
    };

    let root = pdd_runtime::jit::workspace_root(cwd);
    let policy = pdd_core::runtime_scope::load_runtime_upload_policy(&root).map_err(|err| {
        emit_jit_preflight_error(
            json,
            err.exit_code(),
            "pdd.json",
            err.code(),
            "runtime",
            err.message(),
        )
    })?;
    let found = match discover_project_with_runtime_policy(&root, words.is_empty(), &policy) {
        Ok(found) => found,
        Err(err)
            if err.code() == "git-files-unavailable" && pdd_infra::git::git_root(cwd).is_none() =>
        {
            let files = pdd_infra::git::walk_workspace_files(&root).map_err(|msg| {
                emit_jit_preflight_error(json, 4, ".", "discovery-unavailable", "workspace", &msg)
            })?;
            discover_project_with_files_and_runtime_policy(
                &root,
                Some(&files),
                words.is_empty(),
                &policy,
            )
            .map_err(|err| {
                emit_jit_preflight_error(
                    json,
                    err.exit_code(),
                    "pdd-workspace.json",
                    err.code(),
                    "workspace",
                    err.message(),
                )
            })?
        }
        Err(err) => {
            return Err(emit_jit_preflight_error(
                json,
                err.exit_code(),
                "pdd-workspace.json",
                err.code(),
                "workspace",
                err.message(),
            ));
        }
    };
    let words = normalize_selection_words(words, cwd, &root, &found);
    let selection = select_tests(&found, &words);
    if let Some(code) =
        super::affected_test::refuse_missing_index(selection.selected(), json, |_| true)
    {
        return Err(code);
    }
    Ok(())
}
