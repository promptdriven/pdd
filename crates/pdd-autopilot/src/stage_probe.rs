// Prompt: prompts/autopilot/rust-stage-probe.prompt.md

use crate::cli::{AutopilotCommandInput, AutopilotCommandReply};
use crate::cli_helpers::{
    flag_str, make_reply, parse_int_flag, probe_available_providers, role_command, role_config,
};
use crate::machine_config::{configure_workflow, machine_settings};
use crate::providers::select_reviewer_provider;
use crate::run_bundle::{stage_relative, RunBundle};
use crate::runner::{remove_issue_worktree, run_git_env, run_stage_in_worktree, RunStageOptions};
use crate::workflow::{detect_origin_branch, load_workflow, normalize_base_ref};
use pdd_infra::git::git_root;
use serde_json::{json, Value};

pub(crate) fn probe(
    input: &AutopilotCommandInput<'_>,
    role: &str,
    as_json: bool,
) -> Result<AutopilotCommandReply, String> {
    if !matches!(role, "intake" | "builder" | "reviewer" | "fast") {
        return Err("Probe role must be intake, builder, reviewer or fast".into());
    }
    let timeout_ms = flag_str(input.flags, &["probe-timeout-ms"])
        .map(|raw| parse_int_flag(raw, 10, 120_000, "--probe-timeout-ms").map_err(|(_, err)| err))
        .transpose()?
        .unwrap_or(30_000) as u64;
    let settings = machine_settings(input)?;
    let repo = git_root(input.cwd).ok_or("Provider probe requires a Git checkout")?;
    let base = input
        .base_ref
        .map(str::to_owned)
        .unwrap_or_else(|| detect_origin_branch(&repo));
    let trusted = normalize_base_ref(&base).map_err(|e| e.message)?;
    let mut workflow = load_workflow(&repo, Some(&base)).map_err(|e| e.message)?;
    configure_workflow(&mut workflow, settings.as_ref());
    let config = workflow.config;
    let available = probe_available_providers(&config, role, input.env);
    let requested_cli = config
        .machine_roles
        .as_ref()
        .and_then(|roles| roles[role]["cli"].as_str())
        .filter(|cli| !cli.is_empty());
    let (name, cross_family, reviewer_reason, selection_note) = if role == "reviewer" {
        let selected = select_reviewer_provider(&config, None, None, None, Some(&available))
            .map_err(|e| e.message)?;
        let note = selected.description(&config.providers.reviewer);
        (
            selected.reviewer_name,
            Some(selected.cross_family),
            Some(selected.reason),
            Some(note),
        )
    } else {
        let requested = requested_cli
            .or_else(|| (role == "builder").then_some(config.providers.default.as_str()))
            .filter(|cli| available.iter().any(|candidate| candidate == *cli));
        let name = if let Some(cli) = requested {
            cli.to_owned()
        } else {
            let builders = probe_available_providers(&config, "builder", input.env);
            builders
                .iter()
                .find(|cli| **cli == config.providers.default)
                .or_else(|| builders.first())
                .ok_or("No executable provider from the machine and workflow settings")?
                .clone()
        };
        (name, None, None, None)
    };
    let fallback_note = requested_cli
        .filter(|cli| !available.iter().any(|provider| provider == *cli))
        .map(|cli| {
            let launcher = role_command(&config, role, cli).unwrap_or(cli);
            format!("The {role} command {launcher} is unavailable. Using {name} with its own model and effort settings.")
        });
    let resolved_role = if role != "reviewer" && !available.iter().any(|cli| cli == &name) {
        "builder"
    } else {
        role
    };
    let role_config = role_config(&config, resolved_role, &name);
    let mut provider = config.providers.entries[&name].clone();
    provider.account_pool.clear();
    let bundle = RunBundle::create(input.env, &repo.to_string_lossy(), true)?;
    let stage_dir = bundle.stage_paths(role)?;
    let payload = json!({"kind": "provider-probe", "role": role});
    bundle.write_json("issue.json", &payload)?;
    bundle.write_text(
        "brief.md",
        "Read-only provider probe. Report probe success as JSON.\n",
    )?;
    bundle.write_json(&stage_relative(role, "input.json")?, &payload)?;
    let prompt = format!(
        "This is a read-only PDD provider probe for the {role} role.\n\
         Read no files and use no tools.\n\
         Print this JSON object on stdout: {{\"probe\":true}}\n"
    );
    bundle.write_text(&stage_relative(role, "starter-prompt.md")?, &prompt)?;

    let worktree = bundle.dir().join("worktree");
    let path = worktree.to_str().ok_or("Worktree path must be UTF-8")?;
    run_git_env(
        &repo,
        &[
            "-c",
            "core.hooksPath=/dev/null",
            "worktree",
            "add",
            "--detach",
            "--no-checkout",
            path,
            &format!("refs/remotes/{trusted}"),
        ],
        input.env,
    )?;
    let result = run_stage_in_worktree(&RunStageOptions {
        stage: role,
        worktree_path: &worktree,
        provider_name: &name,
        provider_config: &provider,
        read_only: true,
        prompt: &prompt,
        config: &config,
        state_root: input.state_root,
        env: input.env,
        model_override: role_config.and_then(|entry| entry["model"].as_str()),
        command_override: role_command(&config, resolved_role, &name),
        effort: role_config.and_then(|entry| entry["effort"].as_str()),
        accept_file_handoff: true,
        bundle: Some(&bundle),
        log_file_path: None,
        timeout_ms_override: Some(timeout_ms.min(config.timeout_minutes as u64 * 60_000)),
        stall_timeout_ms_override: None,
        now_override_ms: input.now_override_ms,
    });
    remove_issue_worktree(&repo, &worktree, Some(bundle.dir()), None, input.env)?;
    let result = result?;

    let handoff = result
        .json
        .as_ref()
        .filter(|value| result.ok && value["probe"] == true);
    let ok = handoff.is_some();
    let failure = result
        .failure
        .as_ref()
        .map(|f| f.reason.as_str())
        .or_else(|| (!ok).then_some("missing_probe_response"));
    bundle.write_text(
        &stage_relative(role, "agent.log")?,
        &format!(
            "{}\n{}\n{}",
            result.stdout,
            result.stderr,
            result.error.as_deref().unwrap_or("")
        ),
    )?;
    if let Some(value) = handoff {
        bundle.write_json(&stage_relative(role, "out.json")?, value)?;
    }
    let report = json!({
        "ok":ok, "role":role, "provider":name, "crossFamily":cross_family,
        "runDir":bundle.dir(), "failure":failure, "durationMs":result.duration_ms,
        "reviewerReason":reviewer_reason, "reviewerSelection":selection_note, "providerFallback":fallback_note,
        "failureBucket":result.failure.as_ref().map(|f| f.bucket.as_str()),
    });
    let mut event = report.as_object().cloned().unwrap_or_default();
    event.insert("event".into(), Value::String("provider-probe".into()));
    bundle.append_event(event)?;
    let mut message = if let Some(reason) = failure {
        format!("{name} {role} probe failed ({reason})")
    } else {
        format!("{name} {role} probe passed")
    };
    for note in [fallback_note, selection_note].into_iter().flatten() {
        message.push_str(&format!("\n{note}"));
    }
    bundle.write_text("verify-proof.md", &format!("{message}\n"))?;
    Ok(make_reply(
        if ok { 0 } else { 1 },
        &format!("{message}\nEvidence is in {}.", stage_dir.display()),
        report,
        as_json,
    ))
}
