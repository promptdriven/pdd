//! Single clean 0.1.57 Autopilot CLI dispatcher (`start`, `stop`, `status`, `tick`,
//! `cluster`, `investigate`, `eject`) matching `src/autopilot/cli-and-ledger.mjs`.

pub use crate::cli_helpers::{
    AutopilotCommandInput, AutopilotCommandReply, AutopilotFlag, StageRunnerFn,
};

use crate::breaker::{
    check_post_merge_health, clear_breaker_state, iso_from_ms, now_ms, read_breaker_state,
    trip_circuit_breaker, BreakerState, PostMergeHealthInput, PostMergeHealthResult,
};
use crate::claims::{
    detect_dependency_cycles, fetch_blocked_by, filter_trusted_comments, link_blocked_by,
    resolve_pinned_repo, GhClient, NativeGhClient,
};
use crate::cli_helpers::{
    flag_bool, flag_str, fmt_comments, is_open_issue, list_recent_commits, list_repo_files,
    make_reply, parse_int_flag, resolve_mode_and_breaker, run_stage, validate_provider,
};
use crate::ledger::{
    append_ledger_entry, read_ledger, read_runner_state, save_runner_state, validate_cluster_plan,
};
use crate::parallel::{
    compute_status_capacity, extract_explicit_cli_resources, resolve_limits_for_repo,
};
use crate::redaction::{autopilot_state_root, redact_outbound, register_env_secrets};
use crate::tick::cmd_tick;
use crate::workflow::{
    eject_playbook, load_workflow, load_workflow_bundled_fallback, WorkflowError,
};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

const INVESTIGATE_KEYS: &[&str] = &[
    "root_cause",
    "evidence",
    "recommended_layer",
    "recommended_fix",
    "report_markdown",
];
const INVESTIGATE_LAYERS: &[&str] = &["architecture", "lint", "test", "playbook"];

fn cmd_cluster(
    input: &AutopilotCommandInput<'_>,
    state_root: &Path,
    as_json: bool,
) -> Result<AutopilotCommandReply, (i32, String, String)> {
    let limit = match flag_str(input.flags, &["limit"]) {
        Some(raw) => parse_int_flag(raw, 1, 200, "--limit")
            .map_err(|(c, m)| (c, m, "invalid_flag".to_string()))? as usize,
        None => 50,
    };
    let apply = flag_bool(input.flags, &["apply"]);
    if !apply || crate::cli_helpers::no_pr(input) {
        let settings = crate::machine_config::machine_settings(input)
            .map_err(|err| (2, err, "invalid_machine_config".into()))?;
        let mut wf =
            load_workflow(input.cwd, input.base_ref).map_err(|err| (2, err.message, err.code))?;
        crate::machine_config::configure_workflow(&mut wf, settings.as_ref());
        crate::machine_config::ensure_bundled_provider(input, &wf, settings.as_ref())
            .map_err(|err| (2, err, "invalid_provider".into()))?;
        let provider = validate_provider(&wf.config, flag_str(input.flags, &["provider", "agent"]))
            .map_err(|(code, message)| (code, message, "invalid_provider".into()))?;
        let repo =
            resolve_pinned_repo(input.cwd).map_err(|err| (1, err, "invalid_pinned_repo".into()))?;
        let native = NativeGhClient::new(input.env);
        let gh = input.gh.unwrap_or(&native);
        let mut limits = resolve_limits_for_repo(
            input.cwd,
            Some(&wf.config.base),
            &wf.config,
            input.flags,
            None,
            false,
            input.env,
        )?;
        crate::machine_config::cap_limits(&mut limits, settings.as_ref());
        let root = settings
            .as_ref()
            .and_then(|cfg| cfg["worktree_root"].as_str())
            .filter(|path| !path.is_empty())
            .map(Path::new)
            .unwrap_or(state_root);
        let wt_root = crate::parallel::default_worktree_root_for(root, input.cwd);
        let preview = crate::triage::Preview {
            input,
            gh,
            state: state_root,
            repo: &repo,
            cfg: &wf.config,
            provider: &provider,
            as_json,
            worktree_root: &wt_root,
            limits: &limits,
        };
        let lock = crate::claims::acquire_local_tick_lock(
            &state_root.join("locks").join(format!(
                "{}.tick.lock",
                pdd_infra::fs_safe::short_hash(&repo.full_name.to_ascii_lowercase())
            )),
            i64::MAX,
            input.now_override_ms,
            None,
        )
        .map_err(|err| (1, err, "lock_error".into()))?;
        if !lock.acquired {
            return Ok(make_reply(
                0,
                "Autopilot is already checking this repository.",
                json!({"ok":true,"subcommand":"cluster","status":"skipped","reason":"local-lock-busy"}),
                as_json,
            ));
        }
        let active_paths: Vec<_> =
            crate::parallel::read_active_workers(state_root, &repo.full_name)
                .into_iter()
                .map(|worker| std::path::PathBuf::from(worker.worktree_path))
                .collect();
        crate::parallel::prune_stale_worktrees(input.cwd, &wt_root, &active_paths, input.env);
        let preview_limit = if flag_str(input.flags, &["limit"]).is_some() {
            limit
        } else {
            usize::MAX
        };
        let result = crate::triage::open_issues(gh, state_root, &repo, preview_limit)
            .and_then(|issues| preview.run(&issues, false, &[]));
        crate::claims::release_local_tick_lock(&lock);
        return result.map_err(|err| (1, err, "cluster_failed".into()));
    }
    let wf = load_workflow(input.cwd, input.base_ref).map_err(|e| (2, e.message, e.code))?;
    let repo =
        resolve_pinned_repo(input.cwd).map_err(|e| (1, e, "invalid_pinned_repo".to_string()))?;
    let provider_name =
        validate_provider(&wf.config, flag_str(input.flags, &["provider", "agent"]))
            .map_err(|(c, m)| (c, m, "invalid_provider".to_string()))?;
    let native_gh = NativeGhClient::new(input.env);
    let gh: &dyn GhClient = input.gh.unwrap_or(&native_gh);

    let raw_issues = gh
        .rest(
            "GET",
            &format!(
                "repos/{}/{}/issues?state=open&per_page=100",
                repo.owner, repo.repo
            ),
            None,
        )
        .map_err(|e| (1, e.message, e.code))?;
    let open_issues: Vec<Value> = raw_issues
        .as_array()
        .map(|a| {
            a.iter()
                .filter(|v| is_open_issue(v))
                .take(limit)
                .cloned()
                .collect()
        })
        .unwrap_or_default();

    let mut sanitized = Vec::new();
    let mut node_id_by_num: BTreeMap<u64, String> = BTreeMap::new();
    let mut stripped_untrusted = 0usize;

    for iss in &open_issues {
        let num = iss.get("number").and_then(Value::as_u64).unwrap_or(0);
        if let Some(nid) = iss.get("node_id").and_then(Value::as_str) {
            node_id_by_num.insert(num, nid.to_string());
        }
        let comments_count = iss.get("comments").and_then(Value::as_u64).unwrap_or(1);
        let trusted = if comments_count == 0 {
            Vec::new()
        } else {
            let raw_c = gh
                .rest(
                    "GET",
                    &format!(
                        "repos/{}/{}/issues/{num}/comments?per_page=100",
                        repo.owner, repo.repo
                    ),
                    None,
                )
                .map_err(|e| (1, e.message, e.code))?;
            let filt = filter_trusted_comments(
                &repo.owner,
                &repo.repo,
                raw_c.as_array().map(Vec::as_slice).unwrap_or(&[]),
                &wf.config.trusted_users,
                gh,
            );
            stripped_untrusted += filt.stripped_count;
            filt.trusted_comments
        };
        sanitized.push(json!({
            "number": num,
            "title": iss.get("title").and_then(Value::as_str).unwrap_or(""),
            "body": iss.get("body").and_then(Value::as_str).unwrap_or(""),
            "labels": iss.get("labels").cloned().unwrap_or_else(|| json!([])),
            "comments": fmt_comments(&trusted),
        }));
    }

    let (repo_files, repo_files_truncated) = list_repo_files(input.cwd, input.env);
    let payload = json!({
        "repo": repo.full_name,
        "base_branch": wf.config.base,
        "protected_paths": wf.config.protected_paths,
        "open_issues": sanitized,
        "repo_files": repo_files,
        "repo_files_truncated": repo_files_truncated,
        "recent_commits": list_recent_commits(input.cwd, &wf.config.base, input.env),
    });
    let res = run_stage(
        input,
        "cluster",
        "BACKLOG-PLANNER.md",
        input.cwd,
        &wf.config,
        &provider_name,
        true,
        &payload,
        state_root,
    )
    .map_err(|e| (1, e, "cluster_failed".to_string()))?;

    let Some(ref plan_json) = res.json else {
        return Ok(make_reply(
            1,
            "BACKLOG-PLANNER failed (missing JSON plan)",
            json!({ "ok": false, "subcommand": "cluster", "error": "cluster_failed" }),
            as_json,
        ));
    };
    if !res.ok {
        return Ok(make_reply(
            1,
            res.error.as_deref().unwrap_or("BACKLOG-PLANNER failed"),
            json!({ "ok": false, "subcommand": "cluster", "error": res.error }),
            as_json,
        ));
    }

    let validated =
        validate_cluster_plan(plan_json).map_err(|e| (1, e, "invalid_plan".to_string()))?;
    let mut linked = Vec::new();
    let planned: Vec<(u64, u64)> = if apply {
        validated
            .edges
            .iter()
            .copied()
            .filter(|(a, b)| node_id_by_num.contains_key(a) && node_id_by_num.contains_key(b))
            .collect()
    } else {
        Vec::new()
    };

    if apply && (!planned.is_empty() || !validated.bundle_edges.is_empty()) {
        let mut acc: Vec<(String, String)> = Vec::new();
        let mut existing_by_iss: BTreeMap<u64, BTreeSet<u64>> = BTreeMap::new();
        for (&iss_num, iid) in &node_id_by_num {
            let blk = fetch_blocked_by(&repo.owner, &repo.repo, iss_num, gh);
            let set = existing_by_iss.entry(iss_num).or_default();
            if matches!(blk.reason.as_str(), "clear" | "open-blockers" | "truncated") {
                for b in &blk.open_blockers {
                    set.insert(b.number);
                    acc.push((iss_num.to_string(), b.number.to_string()));
                    acc.push((iid.clone(), b.id.clone()));
                }
            }
        }
        let mut all_edges = acc.clone();
        for (a, b) in planned.iter().chain(validated.bundle_edges.iter()) {
            all_edges.push((a.to_string(), b.to_string()));
        }
        if detect_dependency_cycles(&all_edges).has_cycle {
            return Ok(make_reply(
                1,
                "Failed linking blocked-by: cycle-detected",
                json!({ "ok": false, "subcommand": "cluster", "error": "cycle-detected", "linked": linked }),
                as_json,
            ));
        }
        for (iss_num, blk_num) in planned {
            let seen = existing_by_iss.entry(iss_num).or_default();
            if seen.contains(&blk_num) {
                linked
                    .push(json!({ "issue": iss_num, "blockedBy": blk_num, "alreadyLinked": true }));
                continue;
            }
            let iid = &node_id_by_num[&iss_num];
            let bid = &node_id_by_num[&blk_num];
            let lr = link_blocked_by(iid, bid, Some(iss_num), Some(blk_num), &acc, gh);
            if !lr.linked {
                return Ok(make_reply(
                    1,
                    &format!(
                        "Failed linking #{iss_num} blocked-by #{blk_num}: {}",
                        lr.reason
                    ),
                    json!({ "ok": false, "subcommand": "cluster", "error": lr.reason, "linked": linked }),
                    as_json,
                ));
            }
            acc.push((iss_num.to_string(), blk_num.to_string()));
            acc.push((iid.clone(), bid.clone()));
            seen.insert(blk_num);
            linked.push(json!({ "issue": iss_num, "blockedBy": blk_num }));
        }
    }

    let mut entry = Map::new();
    entry.insert("event".to_string(), json!("cluster"));
    entry.insert("applied".to_string(), json!(apply));
    entry.insert("bundles".to_string(), plan_json["bundles"].clone());
    entry.insert(
        "dependencies".to_string(),
        plan_json["dependencies"].clone(),
    );
    entry.insert("linkedCount".to_string(), json!(linked.len()));
    entry.insert(
        "strippedUntrustedComments".to_string(),
        json!(stripped_untrusted),
    );
    let _ = append_ledger_entry(
        Some(state_root),
        &repo.full_name,
        &entry,
        input.now_override_ms,
        input.env,
        &[],
    );

    let suffix = if apply {
        format!(" (linked {} blocked-by)", linked.len())
    } else {
        " (read-only)".to_string()
    };
    Ok(make_reply(
        0,
        &format!(
            "Clustered {} issue(s) for {}{suffix}.",
            open_issues.len(),
            repo.full_name
        ),
        json!({
            "ok": true,
            "subcommand": "cluster",
            "repo": repo.full_name,
            "applied": apply,
            "plan": plan_json,
            "linked": linked,
            "strippedUntrustedComments": stripped_untrusted,
        }),
        as_json,
    ))
}

fn cmd_investigate(
    input: &AutopilotCommandInput<'_>,
    state_root: &Path,
    as_json: bool,
) -> Result<AutopilotCommandReply, (i32, String, String)> {
    let repo = resolve_pinned_repo(input.cwd).ok();
    let wf = if repo.is_some() {
        load_workflow(input.cwd, input.base_ref).map_err(|e| (2, e.message, e.code))?
    } else {
        load_workflow_bundled_fallback(input.cwd, input.base_ref)
            .map_err(|e| (2, e.message, e.code))?
    };
    let repo_key = repo
        .as_ref()
        .map(|r| r.full_name.clone())
        .unwrap_or_else(|| input.cwd.to_string_lossy().into_owned());
    let mut breaker = read_breaker_state(Some(state_root), &repo_key, input.env)
        .map_err(|e| (1, e, "breaker_error".to_string()))?;
    let recent_ledger = read_ledger(Some(state_root), &repo_key, 25, input.env).unwrap_or_default();
    let mut health = PostMergeHealthResult {
        tripped: false,
        trigger: None,
        evidence: None,
    };

    if let Some(ref pinned) = repo {
        if input.gh.is_some() || !input.skip_live_health {
            let watched: Vec<Value> = recent_ledger
                .iter()
                .filter(|e| {
                    e.get("event").and_then(Value::as_str) == Some("tick")
                        && e.get("executed").and_then(Value::as_bool) == Some(true)
                        && matches!(
                            e.get("mergeAction").and_then(Value::as_str),
                            Some("enqueue-mq" | "merge-squash" | "merge-commit")
                        )
                })
                .map(|e| {
                    json!({
                        "sha": e.get("mergeSha").or_else(|| e.get("headSha")),
                        "prNumber": e.get("prNumber"),
                        "mergedAt": e.get("at"),
                        "closedIssues": e.get("closedIssues").cloned().unwrap_or_else(|| json!([])),
                    })
                })
                .collect();
            if !watched.is_empty() {
                let native_gh = NativeGhClient::new(input.env);
                let gh: &dyn GhClient = input.gh.unwrap_or(&native_gh);
                let runs = gh
                    .rest(
                        "GET",
                        &format!(
                            "repos/{}/{}/actions/runs?branch={}&per_page=20",
                            pinned.owner, pinned.repo, wf.config.base
                        ),
                        None,
                    )
                    .ok()
                    .and_then(|r| r.get("workflow_runs").and_then(Value::as_array).cloned())
                    .unwrap_or_default();
                let commits = gh
                    .rest(
                        "GET",
                        &format!(
                            "repos/{}/{}/commits?sha={}&per_page=20",
                            pinned.owner, pinned.repo, wf.config.base
                        ),
                        None,
                    )
                    .ok()
                    .and_then(|v| v.as_array().cloned())
                    .unwrap_or_default();
                let issues = gh
                    .rest(
                        "GET",
                        &format!(
                            "repos/{}/{}/issues?state=open&per_page=30",
                            pinned.owner, pinned.repo
                        ),
                        None,
                    )
                    .ok()
                    .and_then(|v| v.as_array().cloned())
                    .unwrap_or_default();
                if let Ok(h) = check_post_merge_health(&PostMergeHealthInput {
                    watched_merges: &watched,
                    base_ci_runs: &runs,
                    recent_commits: &commits,
                    reopened_issues: &issues,
                    reopen_threshold: 2,
                }) {
                    health = h;
                }
            }
        }
    }

    if health.tripped {
        breaker = trip_circuit_breaker(
            Some(state_root),
            &repo_key,
            health.trigger.as_deref(),
            health.evidence.as_ref(),
            input.now_override_ms,
            input.env,
        )
        .map_err(|e| (1, e, "breaker_error".to_string()))?;
    }

    let mut report: Option<Value> = None;
    let req_prov = flag_str(input.flags, &["provider", "agent"]);
    if input.stage_runner.is_some() || breaker.active || req_prov.is_some() {
        let prov_name = validate_provider(&wf.config, req_prov)
            .map_err(|(c, m)| (c, m, "invalid_provider".to_string()))?;
        let res = run_stage(
            input,
            "investigate",
            "INVESTIGATE.md",
            input.cwd,
            &wf.config,
            &prov_name,
            true,
            &json!({ "repo": repo_key, "breaker": breaker, "health": health, "recent_ledger": recent_ledger }),
            state_root,
        )
        .map_err(|e| (1, e, "investigate_failed".to_string()))?;
        let valid_report = res.ok
            && res.json.as_ref().is_some_and(|j| {
                j.as_object().is_some_and(|o| {
                    INVESTIGATE_KEYS.iter().all(|k| o.contains_key(*k))
                        && o.get("recommended_layer")
                            .and_then(Value::as_str)
                            .is_some_and(|l| INVESTIGATE_LAYERS.contains(&l))
                })
            });
        if valid_report {
            let mut r = res.json.unwrap();
            if let Some(md) = r
                .get("report_markdown")
                .and_then(Value::as_str)
                .map(str::to_string)
            {
                if let Some(o) = r.as_object_mut() {
                    o.insert(
                        "report_markdown".to_string(),
                        Value::String(redact_outbound(&md, &[])),
                    );
                }
            }
            report = Some(r);
        } else if input.stage_runner.is_some() {
            return Ok(make_reply(
                1,
                "Invalid INVESTIGATE output",
                json!({ "ok": false, "subcommand": "investigate", "error": "invalid_investigate_output", "health": health, "breaker": breaker }),
                as_json,
            ));
        }
    }

    let mut entry = Map::new();
    entry.insert("event".to_string(), json!("investigate"));
    entry.insert("tripped".to_string(), json!(health.tripped));
    entry.insert("trigger".to_string(), json!(health.trigger));
    entry.insert("breakerActive".to_string(), json!(breaker.active));
    entry.insert(
        "recommendedLayer".to_string(),
        report
            .as_ref()
            .and_then(|r| r.get("recommended_layer"))
            .cloned()
            .unwrap_or(Value::Null),
    );
    let _ = append_ledger_entry(
        Some(state_root),
        &repo_key,
        &entry,
        input.now_override_ms,
        input.env,
        &[],
    );

    let trig_note = health
        .trigger
        .as_deref()
        .map(|t| format!(" ({t})"))
        .unwrap_or_default();
    Ok(make_reply(
        0,
        &format!(
            "Investigate {repo_key}: breaker={}{trig_note}.",
            if breaker.active { "active" } else { "inactive" }
        ),
        json!({
            "ok": true,
            "subcommand": "investigate",
            "repo": repo.as_ref().map(|r| r.full_name.as_str()),
            "health": health,
            "breaker": breaker,
            "report": report,
        }),
        as_json,
    ))
}

pub fn run_autopilot_command(input: &AutopilotCommandInput<'_>) -> AutopilotCommandReply {
    register_env_secrets(input.env, &[]);
    let as_json = flag_bool(input.flags, &["json"]);
    let state_root = input
        .state_root
        .map(Path::to_path_buf)
        .unwrap_or_else(|| autopilot_state_root(input.env));

    let res: Result<AutopilotCommandReply, (i32, String, String)> = match input.subcommand {
        "setup" => crate::machine_config::setup(input, as_json)
            .map_err(|message| (2, message, "invalid_machine_config".into())),
        "doctor" => {
            if let Some(role) = flag_str(input.flags, &["probe"]) {
                crate::stage_probe::probe(input, role, as_json).map_err(|message| {
                    (
                        2,
                        redact_outbound(&message, &[]),
                        "provider_probe_failed".into(),
                    )
                })
            } else {
                Ok(crate::machine_config::doctor(input, as_json))
            }
        }
        "eject" => {
            let name = input
                .args
                .first()
                .map(String::as_str)
                .or_else(|| flag_str(input.flags, &["playbook"]));
            let Some(pb_name) = name.filter(|s| !s.trim().is_empty()) else {
                return make_reply(
                    2,
                    "Usage: pdd autopilot eject <PLAYBOOK> [--force] [--json]",
                    json!({ "ok": false, "error": "missing_playbook" }),
                    as_json,
                );
            };
            let force = flag_bool(input.flags, &["force"]);
            match eject_playbook(pb_name, input.cwd, force) {
                Ok(out) => Ok(make_reply(
                    0,
                    &format!(
                        "{} {}.",
                        if out.overwritten {
                            "Overwrote"
                        } else {
                            "Wrote"
                        },
                        out.written_path
                    ),
                    json!({
                        "ok": true,
                        "subcommand": "eject",
                        "playbook": pb_name,
                        "writtenPath": out.written_path,
                        "overwritten": out.overwritten,
                    }),
                    as_json,
                )),
                Err(WorkflowError { message, code, .. }) => Err((2, message, code)),
            }
        }
        "status" => {
            let repo = resolve_pinned_repo(input.cwd).ok();
            let wf = if repo.is_some() {
                load_workflow(input.cwd, input.base_ref)
            } else {
                load_workflow_bundled_fallback(input.cwd, input.base_ref)
            };
            match wf {
                Err(e) => Err((2, e.message, e.code)),
                Ok(wf) => {
                    let repo_key = repo
                        .as_ref()
                        .map(|r| r.full_name.clone())
                        .unwrap_or_else(|| input.cwd.to_string_lossy().into_owned());
                    let breaker = read_breaker_state(Some(&state_root), &repo_key, input.env)
                        .unwrap_or_else(|_| BreakerState::inactive());
                    let runner = read_runner_state(Some(&state_root), &repo_key, input.env);
                    let recent_ledger = read_ledger(Some(&state_root), &repo_key, 10, input.env)
                        .unwrap_or_default();
                    let effective_mode = if breaker.active {
                        "observe"
                    } else {
                        wf.config.mode.as_str()
                    };
                    let running = runner
                        .as_ref()
                        .and_then(|r| r.get("running"))
                        .and_then(Value::as_bool)
                        .unwrap_or(false);
                    let queue = repo
                        .as_ref()
                        .map(|repo| crate::triage::read_review_queue(&state_root, repo))
                        .unwrap_or_default();
                    let capacity = compute_status_capacity(
                        input.cwd,
                        &state_root,
                        &repo_key,
                        &wf.config,
                        runner.as_ref(),
                        input.env,
                    );
                    Ok(make_reply(
                        0,
                        &format!(
                            "Autopilot ({repo_key}): mode={effective_mode}, runner={}, breaker={}, capacity={}, ledger={}, queued reviews={}.",
                            if running { "running" } else { "stopped" },
                            if breaker.active { "active" } else { "inactive" },
                            capacity.summary,
                            recent_ledger.len(),
                            queue.len()
                        ),
                        json!({
                            "ok": true,
                            "subcommand": "status",
                            "repo": repo.as_ref().map(|r| r.full_name.as_str()),
                            "workflowSource": wf.source,
                            "workflowRef": wf.source_ref,
                            "mode": effective_mode,
                            "configuredMode": wf.config.mode,
                            "effectiveMode": effective_mode,
                            "breaker": breaker,
                            "runner": runner,
                            "capacity": capacity,
                            "recentLedger": recent_ledger,
                            "queue": queue,
                        }),
                        as_json,
                    ))
                }
            }
        }
        "start" => {
            let once = flag_bool(input.flags, &["once"]);
            if crate::cli_helpers::no_pr(input) && !once {
                return make_reply(
                    2,
                    "Use --once with pdd autopilot start --no-pr.",
                    json!({"ok": false, "error": "no_pr_requires_once"}),
                    as_json,
                );
            }
            let req_mode = flag_str(input.flags, &["mode"]);
            if let Some(m) = req_mode {
                if m != "observe" && m != "auto" {
                    return make_reply(
                        2,
                        "Use --mode observe or --mode auto.",
                        json!({ "ok": false, "error": "invalid_mode" }),
                        as_json,
                    );
                }
            }
            let mut wf = match load_workflow(input.cwd, input.base_ref) {
                Ok(w) => w,
                Err(e) => {
                    return make_reply(
                        2,
                        &e.message,
                        json!({ "ok": false, "subcommand": "start", "error": e.code, "message": e.message }),
                        as_json,
                    );
                }
            };
            let repo = match resolve_pinned_repo(input.cwd) {
                Ok(r) => r,
                Err(e) => {
                    return make_reply(
                        1,
                        &e,
                        json!({ "ok": false, "subcommand": "start", "error": "invalid_pinned_repo", "message": e }),
                        as_json,
                    );
                }
            };
            let settings = match crate::machine_config::machine_settings(input) {
                Ok(settings) => settings,
                Err(e) => {
                    return make_reply(
                        2,
                        &e,
                        json!({"ok": false, "error": "invalid_machine_config", "message": e}),
                        as_json,
                    )
                }
            };
            crate::machine_config::configure_workflow(&mut wf, settings.as_ref());
            if let Err(message) =
                crate::machine_config::ensure_bundled_provider(input, &wf, settings.as_ref())
            {
                return make_reply(
                    2,
                    &message,
                    json!({"ok": false, "error": "invalid_provider", "message": message}),
                    as_json,
                );
            }
            let provider_name = match validate_provider(
                &wf.config,
                flag_str(input.flags, &["provider", "agent"]),
            ) {
                Ok(p) => p,
                Err((code, msg)) => {
                    return make_reply(
                        code,
                        &msg,
                        json!({ "ok": false, "subcommand": "start", "error": "invalid_provider", "message": msg }),
                        as_json,
                    );
                }
            };
            match resolve_mode_and_breaker(
                req_mode,
                &wf.config.mode,
                &wf.source_ref,
                &repo.full_name,
                Some(&state_root),
                input.now_override_ms,
                input.env,
                true,
                false,
            ) {
                Err((code, msg, key)) => Err((code, msg, key)),
                Ok((_breaker, effective_mode)) => {
                    let mut limits = match resolve_limits_for_repo(
                        input.cwd,
                        Some(&wf.config.base),
                        &wf.config,
                        input.flags,
                        None,
                        true,
                        input.env,
                    ) {
                        Ok(l) => l,
                        Err(e) => {
                            return make_reply(
                                e.0,
                                &e.1,
                                json!({ "ok": false, "subcommand": "start", "error": e.2, "message": e.1 }),
                                as_json,
                            )
                        }
                    };
                    crate::machine_config::cap_limits(&mut limits, settings.as_ref());
                    let interval = settings
                        .as_ref()
                        .and_then(|cfg| cfg["check_interval_minutes"].as_i64())
                        .unwrap_or(if limits.profile == "vm" { 5 } else { 15 });
                    let runner_data = json!({
                        "v": 1,
                        "running": true,
                        "checkIntervalMinutes": interval,
                        "repo": repo.full_name,
                        "mode": effective_mode,
                        "provider": provider_name,
                        "resources": limits,
                        "resourceOverrides": extract_explicit_cli_resources(input.flags),
                        "updatedAt": iso_from_ms(input.now_override_ms.unwrap_or_else(now_ms)),
                    });
                    let state_file = save_runner_state(
                        Some(&state_root),
                        &repo.full_name,
                        &runner_data,
                        input.env,
                    )
                    .map_err(|e| (1, e, "state_error".to_string()));
                    match state_file {
                        Err(e) => Err(e),
                        Ok(sf) => {
                            let mut entry = Map::new();
                            entry.insert("event".to_string(), json!("start"));
                            entry.insert("mode".to_string(), json!(effective_mode));
                            entry.insert("provider".to_string(), json!(provider_name));
                            entry.insert("resources".to_string(), json!(limits));
                            entry.insert("once".to_string(), json!(once));
                            let _ = append_ledger_entry(
                                Some(&state_root),
                                &repo.full_name,
                                &entry,
                                input.now_override_ms,
                                input.env,
                                &[],
                            );
                            if once {
                                match cmd_tick(input, &state_root, as_json) {
                                    Err(e) => Err(e),
                                    Ok(tr) => {
                                        let text = if !tr.stdout.is_empty() {
                                            tr.stdout.clone()
                                        } else {
                                            tr.stderr.clone()
                                        };
                                        Ok(make_reply(
                                            tr.exit_code,
                                            &text,
                                            json!({
                                                "ok": tr.exit_code == 0,
                                                "subcommand": "start",
                                                "repo": repo.full_name,
                                                "mode": effective_mode,
                                                "resources": limits,
                                                "stateFile": sf.to_string_lossy(),
                                                "tick": tr.json,
                                            }),
                                            as_json,
                                        ))
                                    }
                                }
                            } else {
                                Ok(make_reply(
                                    0,
                                    &format!(
                                        "Autopilot registered for {} (mode={effective_mode}, provider={provider_name}, profile={}, maxParallel={}, configured interval {interval}m).",
                                        repo.full_name,
                                        limits.profile,
                                        limits.max_parallel
                                    ),
                                    json!({
                                        "ok": true,
                                        "subcommand": "start",
                                        "repo": repo.full_name,
                                        "mode": effective_mode,
                                        "provider": provider_name,
                                        "resources": limits,
                                        "checkIntervalMinutes": interval,
                                        "stateFile": sf.to_string_lossy(),
                                    }),
                                    as_json,
                                ))
                            }
                        }
                    }
                }
            }
        }
        "stop" => {
            let repo = resolve_pinned_repo(input.cwd).ok();
            let repo_key = repo
                .as_ref()
                .map(|r| r.full_name.clone())
                .unwrap_or_else(|| input.cwd.to_string_lossy().into_owned());
            let runner_data = json!({
                "v": 1,
                "running": false,
                "repo": repo.as_ref().map(|r| r.full_name.as_str()),
                "mode": "observe",
                "updatedAt": iso_from_ms(input.now_override_ms.unwrap_or_else(now_ms)),
            });
            match save_runner_state(Some(&state_root), &repo_key, &runner_data, input.env) {
                Err(e) => Err((1, e, "state_error".to_string())),
                Ok(sf) => {
                    let clear = flag_str(input.flags, &["mode"]) == Some("observe")
                        || flag_bool(input.flags, &["clearBreaker", "clear-breaker"]);
                    let breaker = if clear {
                        clear_breaker_state(
                            Some(&state_root),
                            &repo_key,
                            input.now_override_ms,
                            input.env,
                        )
                    } else {
                        read_breaker_state(Some(&state_root), &repo_key, input.env)
                    }
                    .unwrap_or_else(|_| BreakerState::inactive());
                    let mut entry = Map::new();
                    entry.insert("event".to_string(), json!("stop"));
                    entry.insert("breakerActive".to_string(), json!(breaker.active));
                    let _ = append_ledger_entry(
                        Some(&state_root),
                        &repo_key,
                        &entry,
                        input.now_override_ms,
                        input.env,
                        &[],
                    );
                    Ok(make_reply(
                        0,
                        &format!("Autopilot stopped for {repo_key}."),
                        json!({
                            "ok": true,
                            "subcommand": "stop",
                            "repo": repo.as_ref().map(|r| r.full_name.as_str()),
                            "running": false,
                            "stateFile": sf.to_string_lossy(),
                            "breaker": breaker,
                        }),
                        as_json,
                    ))
                }
            }
        }
        "cluster" => cmd_cluster(input, &state_root, as_json),
        "tick" | "go" => cmd_tick(input, &state_root, as_json),
        "investigate" => cmd_investigate(input, &state_root, as_json),
        other => Ok(make_reply(
            2,
            &format!("Unknown Autopilot subcommand \"{other}\"."),
            json!({ "ok": false, "error": "unknown_subcommand" }),
            as_json,
        )),
    };

    match res {
        Ok(r) => r,
        Err((code, msg, err_code)) => make_reply(
            code,
            &msg,
            json!({
                "ok": false,
                "subcommand": input.subcommand,
                "error": err_code,
                "message": msg,
            }),
            as_json,
        ),
    }
}
