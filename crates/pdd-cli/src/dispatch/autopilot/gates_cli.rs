// Prompt: prompts/cli/autopilot-gates.prompt.md

//! Git inspection and CLI subcommand handlers for `pdd autopilot check-policy`,
//! `verify-receipt`, and `ship-check`.

use super::*;
use crate::dispatch::autopilot::profile::{
    Profile, ProfileMode, INVALID_PROFILE_MESSAGE, LOCAL_ONLY_ENV,
};
use crate::dispatch::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_infra::git::{git_exec, git_root, git_show, resolve_commit, split_null_tokens};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

pub(crate) fn git_show_optional(
    root: &Path,
    commit_sha: &str,
    rel_path: &str,
) -> Result<Option<String>, String> {
    let spec = format!("{commit_sha}:{rel_path}");
    let listed = git_exec(root, &["ls-tree", "-z", commit_sha, "--", rel_path]);
    if !listed.ok() {
        return Err(listed.stderr_utf8());
    }
    if listed.stdout_utf8().is_empty() {
        return Ok(None);
    }
    git_show(root, &spec).map(Some)
}

fn policy_error_result(
    base_ref: &str,
    diff_ref: &str,
    code: &str,
    message: impl Into<String>,
    path: Option<&str>,
) -> PolicyResult {
    PolicyResult {
        ok: false,
        mode: "observe".to_string(),
        code_space: "on_demand".to_string(),
        max_concurrent: Value::String("auto".to_string()),
        draft_pr_only: false,
        max_repair_rounds: DEFAULT_MAX_REPAIR_ROUNDS,
        max_turns: None,
        max_cost_usd: None,
        timeout_minutes: None,
        trusted_users: Vec::new(),
        stage_approvers: Vec::new(),
        base_ref: base_ref.to_string(),
        diff_ref: diff_ref.to_string(),
        protected_paths: Vec::new(),
        product_plan_max_tokens: DEFAULT_PRODUCT_PLAN_MAX_TOKENS,
        env: BTreeMap::new(),
        prd_tokens: None,
        product_plan_tokens: None,
        violations: vec![GateViolation::new(code, message, path)],
        warnings: Vec::new(),
    }
}

pub(crate) fn evaluate_policy_from_git(
    cwd: &Path,
    base_ref: &str,
    diff_ref: &str,
) -> (PolicyResult, Option<String>, Option<String>) {
    let Some(root) = git_root(cwd) else {
        return (
            policy_error_result(
                base_ref,
                diff_ref,
                "not_git_repo",
                "pdd autopilot check-policy must run inside a Git repository.",
                None,
            ),
            None,
            None,
        );
    };

    let Some(base_sha) = resolve_commit(&root, base_ref) else {
        return (
            policy_error_result(
                base_ref,
                diff_ref,
                "invalid_base_ref",
                format!("Cannot resolve base ref \"{base_ref}\". Pass --base <ref>."),
                None,
            ),
            None,
            None,
        );
    };

    let Some(diff_sha) = resolve_commit(&root, diff_ref) else {
        return (
            policy_error_result(
                base_ref,
                diff_ref,
                "invalid_diff_ref",
                format!("Cannot resolve diff ref \"{diff_ref}\". Pass --diff-ref <ref>."),
                None,
            ),
            Some(base_sha),
            None,
        );
    };

    let workflow_md = match git_show_optional(&root, &base_sha, "WORKFLOW.md") {
        Ok(v) => v,
        Err(e) => {
            return (
                policy_error_result(
                    base_ref,
                    diff_ref,
                    "git_read_failed",
                    format!("Failed reading {base_ref}:WORKFLOW.md: {e}"),
                    Some("WORKFLOW.md"),
                ),
                Some(base_sha),
                Some(diff_sha),
            );
        }
    };
    let triage_md = match git_show_optional(&root, &base_sha, ".pdd/autopilot/triage.md") {
        Ok(v) => v,
        Err(e) => {
            return (
                policy_error_result(
                    base_ref,
                    diff_ref,
                    "git_read_failed",
                    format!("Failed reading {base_ref}:.pdd/autopilot/triage.md: {e}"),
                    Some(".pdd/autopilot/triage.md"),
                ),
                Some(base_sha),
                Some(diff_sha),
            );
        }
    };
    let prd_md = match git_show_optional(&root, &base_sha, PRD_PATH) {
        Ok(v) => v,
        Err(e) => {
            return (
                policy_error_result(
                    base_ref,
                    diff_ref,
                    "git_read_failed",
                    format!("Failed reading {base_ref}:{PRD_PATH}: {e}"),
                    Some(PRD_PATH),
                ),
                Some(base_sha),
                Some(diff_sha),
            );
        }
    };
    let product_plan_md = match git_show_optional(&root, &base_sha, PRODUCT_PLAN_PATH) {
        Ok(v) => v,
        Err(e) => {
            return (
                policy_error_result(
                    base_ref,
                    diff_ref,
                    "git_read_failed",
                    format!("Failed reading {base_ref}:{PRODUCT_PLAN_PATH}: {e}"),
                    Some(PRODUCT_PLAN_PATH),
                ),
                Some(base_sha),
                Some(diff_sha),
            );
        }
    };

    let range = format!("{base_sha}...{diff_sha}");
    let diff_out = git_exec(
        &root,
        &[
            "-c",
            "core.quotepath=false",
            "diff",
            "--name-only",
            "--no-renames",
            "--ignore-submodules=none",
            "-z",
            &range,
            "--",
        ],
    );
    if !diff_out.ok() {
        return (
            policy_error_result(
                base_ref,
                diff_ref,
                "git_diff_failed",
                format!(
                    "Failed running git diff {base_ref}...{diff_ref}: {}",
                    diff_out.stderr_utf8().trim()
                ),
                None,
            ),
            Some(base_sha),
            Some(diff_sha),
        );
    }

    let paths = diff_out.stdout_utf8();
    if paths.contains('\u{fffd}') {
        return (
            policy_error_result(
                base_ref,
                diff_ref,
                "git_diff_failed",
                "Git diff contains a path that cannot be checked as UTF-8.",
                None,
            ),
            Some(base_sha),
            Some(diff_sha),
        );
    }
    let changed_files: Vec<String> = split_null_tokens(&paths)
        .into_iter()
        .filter(|s| !s.is_empty())
        .collect();

    let diff_product_plan_md = if changed_files.iter().any(|f| f == PRODUCT_PLAN_PATH) {
        match git_show_optional(&root, &diff_sha, PRODUCT_PLAN_PATH) {
            Ok(v) => v,
            Err(e) => {
                return (
                    policy_error_result(
                        base_ref,
                        diff_ref,
                        "git_read_failed",
                        format!("Failed reading {diff_ref}:{PRODUCT_PLAN_PATH}: {e}"),
                        Some(PRODUCT_PLAN_PATH),
                    ),
                    Some(base_sha),
                    Some(diff_sha),
                );
            }
        }
    } else {
        None
    };

    let diff_prd_md = if changed_files
        .iter()
        .any(|f| f.eq_ignore_ascii_case(PRD_PATH))
    {
        match git_show_optional(&root, &diff_sha, PRD_PATH) {
            Ok(v) => v,
            Err(e) => {
                return (
                    policy_error_result(
                        base_ref,
                        diff_ref,
                        "git_read_failed",
                        format!("Failed reading {diff_ref}:{PRD_PATH}: {e}"),
                        Some(PRD_PATH),
                    ),
                    Some(base_sha),
                    Some(diff_sha),
                );
            }
        }
    } else {
        None
    };

    let result = check_policy(&PolicyInput {
        base_ref,
        diff_ref,
        workflow_md: workflow_md.as_deref(),
        triage_md: triage_md.as_deref(),
        prd_md: prd_md.as_deref(),
        diff_prd_md: diff_prd_md.as_deref(),
        product_plan_md: product_plan_md.as_deref(),
        diff_product_plan_md: diff_product_plan_md.as_deref(),
        changed_files: &changed_files,
    });
    (result, Some(base_sha), Some(diff_sha))
}

pub(crate) fn load_and_verify_receipt(
    cwd: &Path,
    receipt_path_raw: &str,
    head_sha_opt: Option<&str>,
) -> ReceiptResult {
    let expected_sha = match head_sha_opt.map(str::trim).filter(|s| !s.is_empty()) {
        Some(s) => s.to_string(),
        None => match git_root(cwd).and_then(|r| resolve_commit(&r, "HEAD")) {
            Some(s) => s,
            None => {
                return ReceiptResult {
                    ok: false,
                    head_sha: String::new(),
                    violations: vec![GateViolation::new(
                        "missing_head_sha",
                        "Cannot resolve HEAD commit SHA; pass --head-sha <sha>.",
                        None,
                    )],
                    summary: None,
                };
            }
        },
    };

    let path = {
        let p = Path::new(receipt_path_raw);
        if p.is_absolute() {
            p.to_path_buf()
        } else {
            cwd.join(p)
        }
    };
    let meta = match fs::metadata(&path) {
        Ok(m) if m.is_file() => m,
        Ok(_) => {
            return ReceiptResult {
                ok: false,
                head_sha: expected_sha,
                violations: vec![GateViolation::new(
                    "receipt_unreadable",
                    format!("Receipt path \"{receipt_path_raw}\" is not a regular file."),
                    Some(receipt_path_raw),
                )],
                summary: None,
            };
        }
        Err(e) => {
            return ReceiptResult {
                ok: false,
                head_sha: expected_sha,
                violations: vec![GateViolation::new(
                    "receipt_unreadable",
                    format!("Cannot read receipt \"{receipt_path_raw}\": {e}"),
                    Some(receipt_path_raw),
                )],
                summary: None,
            };
        }
    };
    if meta.len() > MAX_RECEIPT_BYTES {
        return ReceiptResult {
            ok: false,
            head_sha: expected_sha,
            violations: vec![GateViolation::new(
                "receipt_unreadable",
                format!("Receipt \"{receipt_path_raw}\" exceeds 1 MiB limit."),
                Some(receipt_path_raw),
            )],
            summary: None,
        };
    }
    let raw = match fs::read_to_string(&path) {
        Ok(s) => s,
        Err(e) => {
            return ReceiptResult {
                ok: false,
                head_sha: expected_sha,
                violations: vec![GateViolation::new(
                    "receipt_unreadable",
                    format!("Cannot read receipt \"{receipt_path_raw}\": {e}"),
                    Some(receipt_path_raw),
                )],
                summary: None,
            };
        }
    };
    let parsed: Value = match serde_json::from_str(&raw) {
        Ok(v) => v,
        Err(e) => {
            return ReceiptResult {
                ok: false,
                head_sha: expected_sha,
                violations: vec![GateViolation::new(
                    "invalid_receipt_json",
                    format!("Receipt \"{receipt_path_raw}\" is not valid JSON: {e}"),
                    Some(receipt_path_raw),
                )],
                summary: None,
            };
        }
    };
    let mut result = verify_receipt(&parsed, &expected_sha);
    if result.ok && parsed.get("schema").and_then(Value::as_str) == Some(RECEIPT_SCHEMA_V2) {
        if let Some(ps_sha) = parsed
            .get("prompt_space")
            .and_then(|v| v.get("sha"))
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            if let Some(root) = git_root(cwd) {
                let anc = git_exec(
                    &root,
                    &["merge-base", "--is-ancestor", ps_sha, &expected_sha],
                );
                if !anc.ok() {
                    result.ok = false;
                    result.violations.push(GateViolation::new(
                        "prompt_space_not_ancestor",
                        format!(
                            "prompt_space.sha \"{ps_sha}\" is not an ancestor of head_sha \"{expected_sha}\"."
                        ),
                        None,
                    ));
                } else {
                    match default_remote_base(&root).and_then(|b| resolve_commit(&root, &b)) {
                        Some(base_sha) => {
                            let range = format!("{base_sha}...{ps_sha}");
                            let diff_out =
                                git_exec(&root, &["diff", "--name-only", "-z", &range, "--"]);
                            if diff_out.ok() {
                                for file in split_null_tokens(&diff_out.stdout_utf8()) {
                                    if is_implementation_code_file(&file) {
                                        result.ok = false;
                                        result.violations.push(GateViolation::new(
                                            "prompt_space_contains_code",
                                            format!(
                                                "Prompt Space commit {ps_sha} contains implementation code file \"{file}\"."
                                            ),
                                            Some(&file),
                                        ));
                                    }
                                }
                            } else {
                                result.ok = false;
                                result.violations.push(GateViolation::new(
                                    "prompt_space_check_failed",
                                    format!("Failed inspecting Prompt Space diff for {ps_sha}."),
                                    None,
                                ));
                            }
                        }
                        None => {
                            result.ok = false;
                            result.violations.push(GateViolation::new(
                                "prompt_space_check_failed",
                                "Cannot resolve remote default branch to verify Prompt Space commit contains zero code.",
                                None,
                            ));
                        }
                    }
                }
            }
        }
    }
    result
}

fn is_implementation_code_file(path: &str) -> bool {
    let lower = path.trim().to_ascii_lowercase();
    if lower.is_empty()
        || lower.ends_with(".prompt.md")
        || lower.ends_with(".prompt.svg")
        || lower.ends_with(".ui.svg")
        || lower.starts_with("prompts/")
        || lower.starts_with("user_stories/")
        || lower.starts_with("contracts/")
        || lower.starts_with("product/")
        || lower.starts_with("docs/")
        || lower.starts_with("test/runtime/")
        || lower.starts_with("tests/runtime/")
        || lower.starts_with(".pdd/")
        || lower == "prd.md"
    {
        return false;
    }
    matches!(
        Path::new(&lower).extension().and_then(|e| e.to_str()),
        Some(
            "rs" | "ts"
                | "tsx"
                | "js"
                | "jsx"
                | "mjs"
                | "cjs"
                | "py"
                | "go"
                | "java"
                | "kt"
                | "swift"
                | "c"
                | "cc"
                | "cpp"
                | "h"
                | "hpp"
                | "cs"
                | "rb"
                | "php"
        )
    )
}

fn write_json(payload: &Value) {
    let text = serde_json::to_string_pretty(payload).unwrap_or_else(|_| "{}".to_string());
    let _ = write_stdout_epipe_safe(&format!("{text}\n"));
}

fn write_violations_text(header: &str, violations: &[GateViolation]) {
    let mut out = format!("{}\n", sanitize_card_field(header, 240));
    for v in violations {
        let msg = sanitize_card_field(&v.message, 320);
        match v.path.as_deref() {
            Some(p) => out.push_str(&format!(
                "  - [{}] ({}) {msg}\n",
                v.code,
                sanitize_card_field(p, 200)
            )),
            None => out.push_str(&format!("  - [{}] {msg}\n", v.code)),
        }
    }
    let _ = write_stdout_epipe_safe(&out);
}

pub(crate) fn default_remote_base(root: &Path) -> Option<String> {
    let origin_head = git_exec(root, &["symbolic-ref", "refs/remotes/origin/HEAD"]);
    if origin_head.ok() {
        let reference = origin_head.stdout_utf8().trim().to_owned();
        return reference
            .starts_with("refs/remotes/origin/")
            .then_some(reference);
    }
    ["refs/remotes/origin/main", "refs/remotes/origin/master"]
        .into_iter()
        .find(|reference| resolve_commit(root, reference).is_some())
        .map(String::from)
}

fn is_trusted_default_remote_base(cwd: &Path, git_ref: &str, pinned_sha: &str) -> bool {
    let Some(root) = git_root(cwd) else {
        return false;
    };
    let resolved = git_exec(&root, &["rev-parse", "--symbolic-full-name", git_ref]);
    resolved.ok()
        && default_remote_base(&root).is_some_and(|base| {
            resolved.stdout_utf8().trim() == base
                && resolve_commit(&root, &base).as_deref() == Some(pinned_sha)
        })
}

pub(crate) fn read_worker_environment(root: &Path) -> Result<BTreeMap<String, String>, String> {
    let commit = default_remote_base(root)
        .and_then(|reference| resolve_commit(root, &reference))
        .ok_or_else(|| "Cannot resolve the remote default branch.".to_string())?;
    let Some(workflow) = git_show_optional(root, &commit, "WORKFLOW.md")? else {
        return Ok(BTreeMap::new());
    };
    let parsed = parse_workflow_frontmatter(&workflow);
    if let Some(problem) = parsed.violations.first() {
        return Err(problem.message.clone());
    }
    Ok(parsed.env)
}

pub(crate) fn run_check_policy(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let as_json = plan.options.get("--json").is_some_and(OptionValue::is_flag);
    let base_ref = plan
        .options
        .get("--base")
        .and_then(OptionValue::as_str)
        .unwrap_or(DEFAULT_BASE_REF);
    let diff_ref = plan
        .options
        .get("--diff-ref")
        .and_then(OptionValue::as_str)
        .unwrap_or(DEFAULT_DIFF_REF);

    let (result, base_sha, diff_sha) = evaluate_policy_from_git(opts.cwd, base_ref, diff_ref);
    if as_json {
        let mut response = json!({
            "schema_version": "pdd.autopilot-policy.v1",
            "ok": result.ok,
            "mode": result.mode,
            "code_space": result.code_space,
            "max_concurrent": result.max_concurrent,
            "draft_pr_only": result.draft_pr_only,
            "max_repair_rounds": result.max_repair_rounds,
            "max_turns": result.max_turns,
            "max_cost_usd": result.max_cost_usd,
            "timeout_minutes": result.timeout_minutes,
            "base_ref": result.base_ref,
            "diff_ref": result.diff_ref,
            "base_sha": base_sha,
            "diff_sha": diff_sha,
            "protected_paths": result.protected_paths,
            "env": result.env,
            "prd_tokens": result.prd_tokens,
            "product_plan_max_tokens": result.product_plan_max_tokens,
            "product_plan_tokens": result.product_plan_tokens,
            "violations": result.violations,
        });
        if !result.warnings.is_empty() {
            response["warnings"] = json!(result.warnings);
        }
        write_json(&response);
    } else if result.ok {
        let _ = write_stdout_epipe_safe(&format!(
            "Policy check PASS (mode: {}, base: {}, diff: {}).\n",
            result.mode, result.base_ref, result.diff_ref
        ));
    } else {
        write_violations_text(
            &format!(
                "Policy check FAIL (mode: {}, base: {}, diff: {}):",
                result.mode, result.base_ref, result.diff_ref
            ),
            &result.violations,
        );
    }
    if !as_json && !result.warnings.is_empty() {
        write_violations_text("Policy warnings:", &result.warnings);
    }
    if result.ok {
        0
    } else {
        1
    }
}

pub(crate) fn run_verify_receipt(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let as_json = plan.options.get("--json").is_some_and(OptionValue::is_flag);
    let Some(receipt_path) = plan.options.get("--receipt").and_then(OptionValue::as_str) else {
        write_stderr_safe(
            "Missing required option --receipt <path> for pdd autopilot verify-receipt. Run pdd autopilot verify-receipt --help.\n",
        );
        return 2;
    };
    let head_sha_opt = plan.options.get("--head-sha").and_then(OptionValue::as_str);

    let mut result = load_and_verify_receipt(opts.cwd, receipt_path, head_sha_opt);
    if let Some(explicit_sha) = head_sha_opt.map(str::trim).filter(|s| !s.is_empty()) {
        let is_full_sha =
            explicit_sha.len() == 40 && explicit_sha.bytes().all(|b| b.is_ascii_hexdigit());
        if !is_full_sha {
            result.ok = false;
            if !result
                .violations
                .iter()
                .any(|v| v.code == "invalid_head_sha")
            {
                result.violations.push(GateViolation::new(
                    "invalid_head_sha",
                    format!(
                        "CLI --head-sha \"{explicit_sha}\" must be a full 40-character hex commit SHA."
                    ),
                    None,
                ));
            }
        }
    }
    if as_json {
        write_json(&json!({
            "schema_version": "pdd.autopilot-receipt-check.v1",
            "ok": result.ok,
            "head_sha": result.head_sha,
            "summary": result.summary,
            "violations": result.violations,
        }));
    } else if result.ok {
        let _ = write_stdout_epipe_safe(&format!(
            "Receipt verified for commit {}.\n",
            result.head_sha
        ));
    } else {
        write_violations_text(
            &format!("Receipt verification FAIL (head_sha: {}):", result.head_sha),
            &result.violations,
        );
    }
    if result.ok {
        0
    } else {
        1
    }
}

pub(crate) fn run_ship_check(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let as_json = plan.options.get("--json").is_some_and(OptionValue::is_flag);
    let Some(receipt_path) = plan.options.get("--receipt").and_then(OptionValue::as_str) else {
        write_stderr_safe(
            "Missing required option --receipt <path> for pdd autopilot ship-check. Run pdd autopilot ship-check --help.\n",
        );
        return 2;
    };
    let base_ref = plan
        .options
        .get("--base")
        .and_then(OptionValue::as_str)
        .unwrap_or(DEFAULT_BASE_REF);
    let diff_ref = plan
        .options
        .get("--diff-ref")
        .and_then(OptionValue::as_str)
        .unwrap_or(DEFAULT_DIFF_REF);
    let ci_green = plan
        .options
        .get("--ci-green")
        .is_some_and(OptionValue::is_flag);
    let head_sha_override = plan.options.get("--head-sha").and_then(OptionValue::as_str);

    let (mut policy, base_sha, diff_sha) = evaluate_policy_from_git(opts.cwd, base_ref, diff_ref);
    if matches!(
        (base_sha.as_deref(), diff_sha.as_deref()),
        (Some(b), Some(d)) if b.eq_ignore_ascii_case(d)
    ) {
        policy.ok = false;
        policy.violations.push(GateViolation::new(
            "same_base_and_diff",
            format!(
                "Base ref \"{base_ref}\" resolves to the same commit as diff ref \"{diff_ref}\"; pass a distinct trusted --base ref."
            ),
            None,
        ));
    }

    let mut receipt = load_and_verify_receipt(opts.cwd, receipt_path, diff_sha.as_deref());
    if let Some(explicit_sha) = head_sha_override.map(str::trim).filter(|s| !s.is_empty()) {
        let mismatch = match diff_sha.as_deref() {
            Some(resolved) => !explicit_sha.eq_ignore_ascii_case(resolved),
            None => true,
        };
        if mismatch {
            receipt.ok = false;
            receipt.violations.push(GateViolation::new(
                "head_sha_diff_mismatch",
                format!(
                    "--head-sha \"{explicit_sha}\" does not match resolved --diff-ref commit \"{}\".",
                    diff_sha.as_deref().unwrap_or("<unresolved>")
                ),
                None,
            ));
        }
    }
    if base_sha
        .as_deref()
        .is_some_and(|sha| !is_trusted_default_remote_base(opts.cwd, base_ref, sha))
    {
        policy.ok = false;
        policy.violations.push(GateViolation::new(
            "untrusted_base_ref",
            format!(
                "Base ref \"{base_ref}\" must still point to the checked commit on the remote default branch."
            ),
            None,
        ));
    }
    let local_only = opts
        .env
        .get(LOCAL_ONLY_ENV)
        .is_some_and(|value| value == "1");
    let (profile_mode, profile_draft_only) = match Profile::load(opts) {
        Ok(profile) if local_only => (ProfileMode::Observe, profile.draft_pr_only),
        Ok(profile) => (profile.mode, profile.draft_pr_only),
        Err(()) => {
            policy.ok = false;
            policy.violations.push(GateViolation::new(
                "invalid_profile",
                INVALID_PROFILE_MESSAGE,
                None,
            ));
            (ProfileMode::Observe, false)
        }
    };
    let cli_draft_only = plan
        .options
        .get("--draft-only")
        .is_some_and(OptionValue::is_flag);
    let declared_surfaces = plan
        .options
        .get("--declared-surface")
        .and_then(OptionValue::as_list)
        .unwrap_or(&[]);
    let observed_surfaces = plan
        .options
        .get("--observed-surface")
        .and_then(OptionValue::as_list)
        .unwrap_or(&[]);
    let result = ship_check_with_surfaces(
        &policy,
        &receipt,
        ci_green,
        profile_mode,
        profile_draft_only || cli_draft_only,
        declared_surfaces,
        observed_surfaces,
    );

    if as_json {
        write_json(&json!({
            "schema_version": "pdd.autopilot-ship-check.v1",
            "ok": result.ok,
            "decision": result.decision,
            "code": result.code,
            "mode": result.mode,
            "base_ref": policy.base_ref,
            "diff_ref": policy.diff_ref,
            "base_sha": base_sha,
            "head_sha": receipt.head_sha,
            "ci_green": ci_green,
            "violations": result.violations,
            "inbox_card": result.inbox_card,
        }));
    } else if result.ok {
        let _ = write_stdout_epipe_safe(&format!(
            "SHIP APPROVED ({}) for {} in mode: {}.\n",
            result.code, receipt.head_sha, result.mode
        ));
    } else if result.code == "observe_mode_inbox_only" {
        let card = result.inbox_card.as_deref().unwrap_or("");
        let _ = write_stdout_epipe_safe(&format!(
            "Auto-merge refused ({}). Hand off via Founder Inbox:\n\n{card}\n",
            result.code
        ));
    } else {
        write_violations_text(
            &format!("SHIP BLOCKED ({}, mode: {}):", result.code, result.mode),
            &result.violations,
        );
    }

    if result.ok {
        0
    } else {
        1
    }
}
