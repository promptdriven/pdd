//! Autopilot tick loop and PR shepherding (`LAND.md`) matching
//! `src/autopilot/cli-and-ledger.mjs`.

use crate::breaker::BreakerState;
use crate::claims::{
    acquire_local_tick_lock, claim_issue, fetch_blocked_by, filter_trusted_comments,
    heartbeat_claim, release_claim, release_local_tick_lock, resolve_bundle_claim,
    resolve_pinned_repo, GhClient, NativeGhClient, PinnedRepo, DEFAULT_LEASE_TTL_MS,
};
use crate::cli_helpers::{
    default_machine_id, flag_bool, flag_str, fmt_comments, has_label, is_open_issue,
    list_recent_commits, list_repo_files, make_reply, open_or_update_pr, parse_int_flag,
    probe_available_providers, read_git, resolve_mode_and_breaker, run_stage, upsert_workpad,
    validate_provider, AutopilotCommandInput, AutopilotCommandReply,
};
use crate::ledger::{append_ledger_entry, read_ledger, should_skip_handled_issue};
use crate::merge_gate::{
    execute_merge_gate, BreakItReceipt, ExecuteMergeGateInput, GateReceipts, ReviewReceipt,
};
use crate::parallel::{resolve_limits_for_repo, select_tick_candidates};
use crate::providers::select_reviewer_provider;
use crate::runner::{create_issue_worktree, remove_issue_worktree};
use crate::verify_gate::{is_sha40, run_verify_gate, RunVerifyGateOptions, UNTRUSTED_SCRIPT_GLOBS};
use crate::workflow::{load_workflow, WorkflowConfig};
use pdd_infra::fs_safe::short_hash;
use serde_json::{json, Map, Value};
use std::path::Path;
use uuid::Uuid;

const CLASSIFIER_CLASSES: &[&str] = &[
    "ready",
    "needs-beef",
    "needs-person",
    "duplicate",
    "already-fixed",
    "cross-repo",
    "out-of-scope",
];
const OPEN_PR_CLOSES_QUERY: &str = "query($owner: String!, $repo: String!) { repository(owner: $owner, name: $repo) { pullRequests(states: OPEN, first: 100) { nodes { number closingIssuesReferences(first: 20) { nodes { number repository { nameWithOwner } } } } } } }";
const CLASSIFIER_MODES: &[&str] = &["bug", "feature", "small-change"];

const PR_THREADS_QUERY: &str = "query($owner:String!,$repo:String!,$number:Int!){repository(owner:$owner,name:$repo){pullRequest(number:$number){reviewThreads(first:100){pageInfo{hasNextPage} nodes{id isResolved comments(first:100){pageInfo{hasNextPage} nodes{author{login} body}}}}}}}";
const LAND_FAIL_CONCLUSIONS: &[&str] = &[
    "failure",
    "timed_out",
    "action_required",
    "startup_failure",
    "cancelled",
];

#[allow(clippy::too_many_arguments)]
fn shepherd_open_pr(
    input: &AutopilotCommandInput<'_>,
    gh: &dyn GhClient,
    repo: &PinnedRepo,
    cfg: &WorkflowConfig,
    builder_name: &str,
    effective_mode: &str,
    dry_run: bool,
    state_root: &Path,
    as_json: bool,
) -> Option<Result<AutopilotCommandReply, (i32, String, String)>> {
    let raw_pulls = gh
        .rest(
            "GET",
            &format!(
                "repos/{}/{}/pulls?state=open&per_page=50",
                repo.owner, repo.repo
            ),
            None,
        )
        .ok()?;
    let raw_list = raw_pulls.as_array()?;
    let label_lower = cfg.label.to_ascii_lowercase();
    let repo_lower = repo.full_name.to_ascii_lowercase();
    let mut prs: Vec<&Value> = raw_list
        .iter()
        .filter(|p| {
            let Some(obj) = p.as_object() else {
                return false;
            };
            let num_ok = obj
                .get("number")
                .and_then(Value::as_u64)
                .is_some_and(|n| n > 0);
            let state_ok = obj
                .get("state")
                .and_then(Value::as_str)
                .unwrap_or("open")
                .eq_ignore_ascii_case("open");
            let not_draft = obj.get("draft").and_then(Value::as_bool) != Some(true);
            let not_merged = obj.get("merged").and_then(Value::as_bool) != Some(true)
                && obj.get("merged_at").is_none_or(Value::is_null);
            let same_repo = p
                .pointer("/head/repo/full_name")
                .and_then(Value::as_str)
                .is_some_and(|n| n.to_ascii_lowercase() == repo_lower);
            let base_ok = p.pointer("/base/ref").and_then(Value::as_str) == Some(cfg.base.as_str());
            let head_ref_ok = p
                .pointer("/head/ref")
                .and_then(Value::as_str)
                .is_some_and(|s| !s.trim().is_empty());
            let head_sha_ok = p
                .pointer("/head/sha")
                .and_then(Value::as_str)
                .is_some_and(is_sha40);
            num_ok
                && state_ok
                && not_draft
                && not_merged
                && same_repo
                && base_ok
                && head_ref_ok
                && head_sha_ok
                && !has_label(p, "pdd:working")
        })
        .collect();
    prs.sort_by_key(|p| usize::from(!has_label(p, &label_lower)));

    for pr in prs {
        let pr_num = pr.get("number").and_then(Value::as_u64).unwrap_or(0);
        let pr_obj: Value = if pr.get("mergeable").is_none() && pr.get("mergeable_state").is_none()
        {
            match gh.rest(
                "GET",
                &format!("repos/{}/{}/pulls/{pr_num}", repo.owner, repo.repo),
                None,
            ) {
                Ok(detail) if detail.is_object() => {
                    let mut merged = pr.as_object().cloned().unwrap_or_default();
                    if let Some(dmap) = detail.as_object() {
                        for (k, v) in dmap {
                            merged.insert(k.clone(), v.clone());
                        }
                    }
                    Value::Object(merged)
                }
                _ => pr.clone(),
            }
        } else {
            pr.clone()
        };
        let head_ref = pr_obj
            .pointer("/head/ref")
            .or_else(|| pr.pointer("/head/ref"))
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let pr_sha = pr_obj
            .pointer("/head/sha")
            .or_else(|| pr.pointer("/head/sha"))
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let m_state = pr_obj
            .get("mergeable_state")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_ascii_lowercase();

        let gql_vars = json!({ "owner": repo.owner, "repo": repo.repo, "number": pr_num });
        let gql = match gh.graphql(PR_THREADS_QUERY, &gql_vars) {
            Ok(v) => v,
            Err(_) => {
                return Some(Ok(make_reply(
                    1,
                    &format!("Failed inspecting PR #{pr_num} review threads."),
                    json!({ "ok": false, "subcommand": "tick", "stage": "land", "prNumber": pr_num, "error": "invalid_pr_threads" }),
                    as_json,
                )));
            }
        };
        let has_gql_errors = gql
            .get("errors")
            .is_some_and(|e| e.as_array().is_none_or(|a| !a.is_empty()));
        let rt = gql.pointer("/data/repository/pullRequest/reviewThreads");
        let t_nodes = rt.and_then(|v| v.get("nodes")).and_then(Value::as_array);
        let has_next = rt
            .and_then(|v| v.pointer("/pageInfo/hasNextPage"))
            .and_then(Value::as_bool);
        if has_gql_errors || t_nodes.is_none() || has_next != Some(false) {
            let err_key = if has_next == Some(true) {
                "review-threads-truncated"
            } else {
                "invalid_pr_threads"
            };
            return Some(Ok(make_reply(
                1,
                &format!("Failed inspecting PR #{pr_num} review threads."),
                json!({ "ok": false, "subcommand": "tick", "stage": "land", "prNumber": pr_num, "error": err_key }),
                as_json,
            )));
        }
        let t_nodes = t_nodes.unwrap();
        let unresolved: Vec<&Value> = t_nodes
            .iter()
            .filter(|t| t.get("isResolved").and_then(Value::as_bool) != Some(true))
            .collect();
        if unresolved.iter().any(|t| {
            t.pointer("/comments/pageInfo/hasNextPage")
                .and_then(Value::as_bool)
                == Some(true)
        }) {
            return Some(Ok(make_reply(
                1,
                &format!("PR #{pr_num} review thread comments truncated."),
                json!({ "ok": false, "subcommand": "tick", "stage": "land", "prNumber": pr_num, "error": "review-thread-comments-truncated" }),
                as_json,
            )));
        }

        let cr_raw = gh
            .rest(
                "GET",
                &format!(
                    "repos/{}/{}/commits/{pr_sha}/check-runs?per_page=100",
                    repo.owner, repo.repo
                ),
                None,
            )
            .unwrap_or(Value::Null);
        let cr_list: Vec<Value> = cr_raw
            .get("check_runs")
            .and_then(Value::as_array)
            .or_else(|| cr_raw.as_array())
            .cloned()
            .unwrap_or_default();
        let failed_checks: Vec<Value> = cr_list
            .iter()
            .filter(|c| {
                c.get("conclusion")
                    .and_then(Value::as_str)
                    .is_some_and(|s| {
                        LAND_FAIL_CONCLUSIONS.contains(&s.to_ascii_lowercase().as_str())
                    })
            })
            .cloned()
            .collect();
        let clean_pr = pr_obj.get("mergeable").and_then(Value::as_bool) != Some(false)
            && m_state != "dirty"
            && m_state != "blocked"
            && failed_checks.is_empty();
        if clean_pr && unresolved.is_empty() {
            continue;
        }

        let raw_ic = gh
            .rest(
                "GET",
                &format!(
                    "repos/{}/{}/issues/{pr_num}/comments?per_page=100",
                    repo.owner, repo.repo
                ),
                None,
            )
            .unwrap_or(Value::Null);
        let filt_iss = filter_trusted_comments(
            &repo.owner,
            &repo.repo,
            raw_ic.as_array().map(Vec::as_slice).unwrap_or(&[]),
            &cfg.trusted_users,
            gh,
        );
        if should_skip_handled_issue(&filt_iss.trusted_comments) {
            continue;
        }
        let raw_rev = gh
            .rest(
                "GET",
                &format!(
                    "repos/{}/{}/pulls/{pr_num}/comments?per_page=100",
                    repo.owner, repo.repo
                ),
                None,
            )
            .unwrap_or(Value::Null);
        let filt_rev = filter_trusted_comments(
            &repo.owner,
            &repo.repo,
            raw_rev.as_array().map(Vec::as_slice).unwrap_or(&[]),
            &cfg.trusted_users,
            gh,
        );
        let mut stripped = filt_iss.stripped_count + filt_rev.stripped_count;
        let mut trusted_threads = Vec::new();
        for th in &unresolved {
            let nodes = th
                .pointer("/comments/nodes")
                .and_then(Value::as_array)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let tf =
                filter_trusted_comments(&repo.owner, &repo.repo, nodes, &cfg.trusted_users, gh);
            stripped += tf.stripped_count;
            if !tf.trusted_comments.is_empty() {
                trusted_threads.push(json!({
                    "id": th.get("id").cloned().unwrap_or(Value::Null),
                    "comments": fmt_comments(&tf.trusted_comments),
                }));
            }
        }
        if clean_pr && trusted_threads.is_empty() {
            continue;
        }
        if dry_run {
            return Some(Ok(make_reply(
                0,
                &format!("Dry-run LAND PR #{pr_num} (0 GitHub mutations)."),
                json!({
                    "ok": true,
                    "subcommand": "tick",
                    "dryRun": true,
                    "mode": effective_mode,
                    "status": "land-dry-run",
                    "prNumber": pr_num,
                    "headSha": pr_sha,
                    "strippedUntrustedComments": stripped,
                }),
                as_json,
            )));
        }

        let coordinator_id = Uuid::new_v4().to_string();
        let machine = default_machine_id();
        let Ok(claim) = claim_issue(
            &repo.owner,
            &repo.repo,
            pr_num,
            &coordinator_id,
            &machine,
            DEFAULT_LEASE_TTL_MS,
            3,
            input.now_override_ms,
            &cfg.trusted_users,
            gh,
        ) else {
            continue;
        };
        if !claim.claimed {
            continue;
        }

        let wt = match create_issue_worktree(
            input.cwd,
            pr_num,
            &head_ref,
            None,
            Some(&cfg.hooks),
            false,
            input.env,
        ) {
            Ok(w) => w,
            Err(e) => {
                let _ = release_claim(
                    &repo.owner,
                    &repo.repo,
                    pr_num,
                    &coordinator_id,
                    claim.label_event_id.as_deref(),
                    claim.comment_id.as_deref(),
                    Some(DEFAULT_LEASE_TTL_MS),
                    input.now_override_ms,
                    &cfg.trusted_users,
                    gh,
                );
                return Some(Err((1, e, "worktree_error".to_string())));
            }
        };

        let failed_summary: Vec<Value> = failed_checks
            .iter()
            .map(|c| {
                json!({
                    "name": c.get("name").and_then(Value::as_str).unwrap_or("check"),
                    "conclusion": c.get("conclusion").and_then(Value::as_str).unwrap_or(""),
                })
            })
            .collect();
        let payload = json!({
            "repo": repo.full_name,
            "pr": {
                "number": pr_num,
                "title": pr_obj.get("title").and_then(Value::as_str).unwrap_or(""),
                "base": cfg.base,
                "head": head_ref,
                "head_sha": pr_sha,
                "mergeable": pr_obj.get("mergeable").cloned().unwrap_or(Value::Null),
                "mergeable_state": m_state,
                "trusted_comments": fmt_comments(&filt_iss.trusted_comments),
                "trusted_review_comments": fmt_comments(&filt_rev.trusted_comments),
                "unresolved_threads": trusted_threads,
                "failed_checks": failed_summary,
            }
        });
        let land_res = run_stage(
            input,
            "land",
            "LAND.md",
            &wt.worktree_path,
            cfg,
            builder_name,
            false,
            &payload,
            state_root,
        );
        let _ = remove_issue_worktree(
            input.cwd,
            &wt.worktree_path,
            None,
            Some(&cfg.hooks),
            input.env,
        );
        let _ = release_claim(
            &repo.owner,
            &repo.repo,
            pr_num,
            &coordinator_id,
            claim.label_event_id.as_deref(),
            claim.comment_id.as_deref(),
            Some(DEFAULT_LEASE_TTL_MS),
            input.now_override_ms,
            &cfg.trusted_users,
            gh,
        );

        let land_res = match land_res {
            Ok(r) => r,
            Err(e) => return Some(Err((1, e, "stage_error".to_string()))),
        };
        let outage = !land_res.ok
            && land_res
                .failure
                .as_ref()
                .is_some_and(|f| f.bucket == "outage");
        let ok_json = land_res.ok && land_res.json.as_ref().is_some_and(Value::is_object);
        let outcome = if ok_json {
            land_res
                .json
                .as_ref()
                .and_then(|v| v.get("outcome"))
                .and_then(Value::as_str)
                .map(str::to_string)
        } else {
            None
        };
        let status = if outage {
            "parked".to_string()
        } else if !ok_json {
            "land-failed".to_string()
        } else if outcome.as_deref() == Some("needs-person") {
            "needs-person".to_string()
        } else {
            outcome.unwrap_or_else(|| "landed".to_string())
        };
        let question = if status == "needs-person" {
            land_res
                .json
                .as_ref()
                .and_then(|v| v.get("question"))
                .and_then(Value::as_str)
                .map(str::to_string)
        } else {
            None
        };
        let checks_text = if outage {
            format!(
                "outage ({})",
                land_res
                    .failure
                    .as_ref()
                    .map(|f| f.reason.as_str())
                    .unwrap_or("outage")
            )
        } else if ok_json {
            format!("LAND {status}")
        } else {
            "land failed (missing/non-object JSON)".to_string()
        };
        let next_text = if status == "needs-person" {
            "Awaiting human resolution."
        } else {
            "PR shepherded (merge gate runs separately)."
        };
        let mut wp_comments = filt_iss.trusted_comments;
        let _ = upsert_workpad(
            gh,
            &repo.owner,
            &repo.repo,
            pr_num,
            &json!({
                "mode": effective_mode,
                "stage": "land",
                "status": status,
                "prNumber": pr_num,
                "headSha": pr_sha,
                "checks": checks_text,
                "next": next_text,
                "question": question,
            }),
            &mut wp_comments,
        );
        let mut le = Map::new();
        le.insert("event".to_string(), json!("tick"));
        le.insert("stage".to_string(), json!("land"));
        le.insert("prNumber".to_string(), json!(pr_num));
        le.insert("headSha".to_string(), json!(pr_sha));
        le.insert("mode".to_string(), json!(effective_mode));
        le.insert("status".to_string(), json!(status));
        le.insert("strippedUntrustedComments".to_string(), json!(stripped));
        let _ = append_ledger_entry(
            Some(state_root),
            &repo.full_name,
            &le,
            input.now_override_ms,
            input.env,
            &[],
        );
        return Some(Ok(make_reply(
            0,
            &format!("Shepherded PR #{pr_num}: {status}."),
            json!({
                "ok": true,
                "subcommand": "tick",
                "stage": "land",
                "prNumber": pr_num,
                "headSha": pr_sha,
                "mode": effective_mode,
                "status": status,
                "strippedUntrustedComments": stripped,
                "question": question,
                "land": if ok_json { land_res.json } else { None },
            }),
            as_json,
        )));
    }
    None
}

pub(crate) fn cmd_tick(
    input: &AutopilotCommandInput<'_>,
    state_root: &Path,
    as_json: bool,
) -> Result<AutopilotCommandReply, (i32, String, String)> {
    let req_mode = flag_str(input.flags, &["mode"]);
    if let Some(m) = req_mode {
        if m != "observe" && m != "auto" {
            return Ok(make_reply(
                2,
                "Use --mode observe or --mode auto.",
                json!({ "ok": false, "error": "invalid_mode" }),
                as_json,
            ));
        }
    }
    let dry_run = flag_bool(input.flags, &["dryRun", "dry-run"]);
    let req_issue = match flag_str(input.flags, &["issue"]) {
        Some(raw) => Some(
            parse_int_flag(raw, 1, 1_000_000_000, "--issue")
                .map_err(|(c, m)| (c, m, "invalid_flag".to_string()))?,
        ),
        None => None,
    };
    let wf = load_workflow(input.cwd, input.base_ref).map_err(|e| (2, e.message, e.code))?;
    let repo =
        resolve_pinned_repo(input.cwd).map_err(|e| (1, e, "invalid_pinned_repo".to_string()))?;
    let builder_name = validate_provider(&wf.config, flag_str(input.flags, &["provider", "agent"]))
        .map_err(|(c, m)| (c, m, "invalid_provider".to_string()))?;
    let (breaker, effective_mode) = resolve_mode_and_breaker(
        req_mode,
        &wf.config.mode,
        &wf.source_ref,
        &repo.full_name,
        Some(state_root),
        input.now_override_ms,
        input.env,
        false,
        dry_run,
    )?;

    let lock_path = state_root.join("locks").join(format!(
        "{}.tick.lock",
        short_hash(&repo.full_name.to_ascii_lowercase())
    ));
    let lock_ttl = (wf.config.timeout_minutes.max(30)) * 60_000;
    let lock = acquire_local_tick_lock(&lock_path, lock_ttl, input.now_override_ms, None)
        .map_err(|e| (1, e, "lock_error".to_string()))?;
    if !lock.acquired {
        return Ok(make_reply(
            0,
            &format!("Tick skipped: local lock busy for {}.", repo.full_name),
            json!({
                "ok": true,
                "subcommand": "tick",
                "status": "skipped",
                "reason": "local-lock-busy",
                "holder": lock.holder,
            }),
            as_json,
        ));
    }

    let result = cmd_tick_locked(
        input,
        state_root,
        &wf.config,
        &repo,
        &builder_name,
        &breaker,
        &effective_mode,
        req_issue,
        dry_run,
        as_json,
    );
    let _ = release_local_tick_lock(&lock);
    result
}

#[allow(clippy::too_many_arguments)]
fn cmd_tick_locked(
    input: &AutopilotCommandInput<'_>,
    state_root: &Path,
    cfg: &WorkflowConfig,
    repo: &PinnedRepo,
    builder_name: &str,
    breaker: &BreakerState,
    effective_mode: &str,
    req_issue: Option<u64>,
    dry_run: bool,
    as_json: bool,
) -> Result<AutopilotCommandReply, (i32, String, String)> {
    let native_gh = NativeGhClient::new(input.env);
    let gh: &dyn GhClient = input.gh.unwrap_or(&native_gh);
    let log_entry = |entry: Map<String, Value>| {
        let _ = append_ledger_entry(
            Some(state_root),
            &repo.full_name,
            &entry,
            input.now_override_ms,
            input.env,
            &[],
        );
    };

    let _limits = resolve_limits_for_repo(
        input.cwd,
        Some(&cfg.base),
        cfg,
        input.flags,
        None,
        false,
        input.env,
    )?;
    let recent_ledger =
        read_ledger(Some(state_root), &repo.full_name, 30, input.env).unwrap_or_default();
    let bundles: Vec<Value> = recent_ledger
        .iter()
        .rev()
        .find(|e| {
            e.get("event").and_then(Value::as_str) == Some("cluster")
                && e.get("bundles").is_some_and(Value::is_array)
        })
        .and_then(|e| e.get("bundles").and_then(Value::as_array).cloned())
        .unwrap_or_default();

    let (open_issues, candidates) = if let Some(num) = req_issue {
        let iss = gh
            .rest(
                "GET",
                &format!("repos/{}/{}/issues/{num}", repo.owner, repo.repo),
                None,
            )
            .map_err(|e| (1, e.message, e.code))?;
        let cands = if is_open_issue(&iss) {
            vec![iss]
        } else {
            Vec::new()
        };
        (cands.clone(), cands)
    } else {
        let raw = gh
            .rest(
                "GET",
                &format!(
                    "repos/{}/{}/issues?state=open&per_page=100",
                    repo.owner, repo.repo
                ),
                None,
            )
            .map_err(|e| (1, e.message, e.code))?;
        let opens: Vec<Value> = raw
            .as_array()
            .map(|a| a.iter().filter(|v| is_open_issue(v)).cloned().collect())
            .unwrap_or_default();
        let open_pulls = gh
            .rest(
                "GET",
                &format!(
                    "repos/{}/{}/pulls?state=open&per_page=100",
                    repo.owner, repo.repo
                ),
                None,
            )
            .ok()
            .and_then(|v| v.as_array().cloned());
        let gql_pulls = gh
            .graphql(
                OPEN_PR_CLOSES_QUERY,
                &json!({ "owner": repo.owner, "repo": repo.repo }),
            )
            .ok();
        let cands = select_tick_candidates(
            &opens,
            open_pulls.as_deref(),
            gql_pulls.as_ref(),
            &repo.full_name,
            cfg,
            &recent_ledger,
        );
        (opens, cands)
    };

    let open_nums: Vec<u64> = open_issues
        .iter()
        .filter_map(|v| v.get("number").and_then(Value::as_u64))
        .collect();

    let mut chosen: Option<Value> = None;
    let mut bundled_children: Vec<u64> = Vec::new();
    let mut chosen_comments: Option<(Vec<Value>, usize)> = None;

    for cand in &candidates {
        let num = cand.get("number").and_then(Value::as_u64).unwrap_or(0);
        let b_info = resolve_bundle_claim(num, &bundles, &open_nums);
        if b_info.skip_as_bundled_child {
            if req_issue.is_some() {
                return Ok(make_reply(
                    0,
                    &format!(
                        "Skipped #{num}: bundled under parent #{}.",
                        b_info.parent_issue.unwrap_or(0)
                    ),
                    json!({
                        "ok": true,
                        "subcommand": "tick",
                        "status": "skipped",
                        "reason": "bundled-child",
                        "issue": num,
                        "parentIssue": b_info.parent_issue,
                    }),
                    as_json,
                ));
            }
            continue;
        }
        let blk = fetch_blocked_by(&repo.owner, &repo.repo, num, gh);
        if blk.blocked {
            if req_issue.is_some() {
                return Ok(make_reply(
                    0,
                    &format!("Skipped #{num}: blocked ({}).", blk.reason),
                    json!({
                        "ok": true,
                        "subcommand": "tick",
                        "status": "skipped",
                        "reason": "blocked-by",
                        "issue": num,
                        "openBlockers": blk.open_blockers,
                        "blockedReason": blk.reason,
                    }),
                    as_json,
                ));
            }
            continue;
        }
        if req_issue.is_none() {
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
                &cfg.trusted_users,
                gh,
            );
            if should_skip_handled_issue(&filt.trusted_comments) {
                continue;
            }
            chosen_comments = Some((filt.trusted_comments, filt.stripped_count));
        }
        chosen = Some(cand.clone());
        bundled_children = b_info.bundled_children;
        break;
    }

    let Some(chosen_issue) = chosen else {
        if req_issue.is_none() {
            if let Some(pr_reply) = shepherd_open_pr(
                input,
                gh,
                repo,
                cfg,
                builder_name,
                effective_mode,
                dry_run,
                state_root,
                as_json,
            ) {
                return pr_reply;
            }
        }
        if !dry_run {
            let mut m = Map::new();
            m.insert("event".to_string(), json!("tick"));
            m.insert("status".to_string(), json!("idle"));
            m.insert("mode".to_string(), json!(effective_mode));
            log_entry(m);
        }
        return Ok(make_reply(
            0,
            &format!("Idle: no eligible unblocked issue for {}.", repo.full_name),
            json!({ "ok": true, "subcommand": "tick", "status": "idle", "mode": effective_mode }),
            as_json,
        ));
    };

    let issue_num = chosen_issue
        .get("number")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let (mut wp_comments, stripped_untrusted) = match chosen_comments {
        Some(pair) => pair,
        None => {
            let raw_c = gh
                .rest(
                    "GET",
                    &format!(
                        "repos/{}/{}/issues/{issue_num}/comments?per_page=100",
                        repo.owner, repo.repo
                    ),
                    None,
                )
                .map_err(|e| (1, e.message, e.code))?;
            let filt = filter_trusted_comments(
                &repo.owner,
                &repo.repo,
                raw_c.as_array().map(Vec::as_slice).unwrap_or(&[]),
                &cfg.trusted_users,
                gh,
            );
            (filt.trusted_comments, filt.stripped_count)
        }
    };

    let issue_ctx = json!({
        "number": issue_num,
        "title": chosen_issue.get("title").and_then(Value::as_str).unwrap_or(""),
        "body": chosen_issue.get("body").and_then(Value::as_str).unwrap_or(""),
        "bundled_children": bundled_children,
        "trusted_comments": fmt_comments(&wp_comments),
    });
    let (repo_files, repo_files_truncated) = list_repo_files(input.cwd, input.env);
    let recent_commits = list_recent_commits(input.cwd, &cfg.base, input.env);

    // Triage helper: ISSUE-CLASSIFIER -> optional ISSUE-BEEFER
    let triage_payload = json!({
        "repo": repo.full_name,
        "base_branch": cfg.base,
        "repo_files": repo_files,
        "repo_files_truncated": repo_files_truncated,
        "recent_commits": recent_commits,
        "issue": issue_ctx,
    });
    let cls_res = run_stage(
        input,
        "classify",
        "ISSUE-CLASSIFIER.md",
        input.cwd,
        cfg,
        builder_name,
        true,
        &triage_payload,
        state_root,
    )
    .map_err(|e| (1, e, "classify_failed".to_string()))?;

    let cls_json = cls_res.json.as_ref();
    let cls_val = cls_json
        .and_then(|j| j.get("class"))
        .and_then(Value::as_str);
    let mode_val = cls_json.and_then(|j| j.get("mode")).and_then(Value::as_str);
    if !cls_res.ok
        || cls_val.is_none_or(|c| !CLASSIFIER_CLASSES.contains(&c))
        || mode_val.is_none_or(|m| !CLASSIFIER_MODES.contains(&m))
    {
        return Ok(make_reply(
            1,
            "Invalid ISSUE-CLASSIFIER result",
            json!({ "ok": false, "subcommand": "tick", "stage": "classify", "issue": issue_num, "error": "invalid_classifier_result" }),
            as_json,
        ));
    }
    let mut cls = cls_val.unwrap().to_string();
    let work_mode = mode_val.unwrap().to_string();
    let mut spec_markdown = String::new();
    let mut stop_question = cls_json.and_then(|j| j.get("question")).cloned();
    let mut beef_json: Option<Value> = None;

    if cls == "needs-beef" {
        let mut bp = triage_payload.as_object().cloned().unwrap_or_default();
        bp.insert(
            "classification".to_string(),
            cls_json.cloned().unwrap_or(Value::Null),
        );
        let b_res = run_stage(
            input,
            "beef",
            "ISSUE-BEEFER.md",
            input.cwd,
            cfg,
            builder_name,
            true,
            &Value::Object(bp),
            state_root,
        )
        .map_err(|e| (1, e, "beef_failed".to_string()))?;
        let b_out = b_res
            .json
            .as_ref()
            .and_then(|j| j.get("outcome"))
            .and_then(Value::as_str);
        if !b_res.ok || !matches!(b_out, Some("ready" | "needs-person")) {
            return Ok(make_reply(
                1,
                "Invalid ISSUE-BEEFER result",
                json!({ "ok": false, "subcommand": "tick", "stage": "beef", "issue": issue_num, "error": "invalid_beefer_result" }),
                as_json,
            ));
        }
        beef_json = b_res.json.clone();
        if b_out == Some("needs-person") {
            cls = "needs-person".to_string();
            stop_question = b_res.json.as_ref().and_then(|j| j.get("question")).cloned();
        } else {
            cls = "ready".to_string();
            spec_markdown = b_res
                .json
                .as_ref()
                .and_then(|j| j.get("spec_markdown"))
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
        }
    }

    if cls == "out-of-scope" {
        let had_label = has_label(&chosen_issue, &cfg.label.to_ascii_lowercase());
        let issue_updated_at = chosen_issue
            .get("updated_at")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let reason = cls_json
            .and_then(|j| j.get("reason"))
            .and_then(Value::as_str)
            .unwrap_or("out-of-scope")
            .to_string();
        if !dry_run {
            let mut m = Map::new();
            m.insert("event".to_string(), json!("tick"));
            m.insert("issue".to_string(), json!(issue_num));
            m.insert("status".to_string(), json!("out-of-scope"));
            m.insert("issueUpdatedAt".to_string(), json!(issue_updated_at));
            m.insert("hadLabel".to_string(), json!(had_label));
            m.insert("mode".to_string(), json!(effective_mode));
            m.insert("reason".to_string(), json!(reason));
            log_entry(m);
        }
        return Ok(make_reply(
            0,
            &format!("Skipped #{issue_num} quietly: out-of-scope (0 GitHub mutations)."),
            json!({
                "ok": true,
                "subcommand": "tick",
                "dryRun": dry_run,
                "mode": effective_mode,
                "status": "out-of-scope",
                "issue": issue_num,
                "reason": reason,
            }),
            as_json,
        ));
    }

    if dry_run {
        return Ok(make_reply(
            0,
            &format!(
                "Dry-run #{issue_num}: class={} (0 GitHub mutations).",
                cls_val.unwrap()
            ),
            json!({
                "ok": true,
                "subcommand": "tick",
                "dryRun": true,
                "mode": effective_mode,
                "issue": issue_num,
                "bundledChildren": bundled_children,
                "strippedUntrustedComments": stripped_untrusted,
                "classification": cls_json,
                "beef": beef_json,
            }),
            as_json,
        ));
    }

    let coordinator_id = Uuid::new_v4().to_string();
    let machine = default_machine_id();
    let claim = claim_issue(
        &repo.owner,
        &repo.repo,
        issue_num,
        &coordinator_id,
        &machine,
        DEFAULT_LEASE_TTL_MS,
        3,
        input.now_override_ms,
        &cfg.trusted_users,
        gh,
    )
    .map_err(|e| (1, e, "claim_failed".to_string()))?;
    if !claim.claimed {
        return Ok(make_reply(
            0,
            &format!(
                "Skipped #{issue_num}: claim not acquired ({}).",
                claim.reason
            ),
            json!({
                "ok": true,
                "subcommand": "tick",
                "status": "skipped",
                "reason": "claim-not-acquired",
                "claimReason": claim.reason,
                "issue": issue_num,
            }),
            as_json,
        ));
    }

    let finish_claim = || {
        let _ = release_claim(
            &repo.owner,
            &repo.repo,
            issue_num,
            &coordinator_id,
            claim.label_event_id.as_deref(),
            claim.comment_id.as_deref(),
            Some(DEFAULT_LEASE_TTL_MS),
            input.now_override_ms,
            &cfg.trusted_users,
            gh,
        );
    };

    if cls != "ready" {
        let _ = upsert_workpad(
            gh,
            &repo.owner,
            &repo.repo,
            issue_num,
            &json!({
                "mode": effective_mode,
                "stage": "triage",
                "status": cls,
                "checks": "n/a",
                "next": if cls == "needs-person" { "Awaiting human answer.".to_string() } else { format!("Stopped ({cls}).") },
                "question": stop_question,
            }),
            &mut wp_comments,
        );
        let mut m = Map::new();
        m.insert("event".to_string(), json!("tick"));
        m.insert("issue".to_string(), json!(issue_num));
        m.insert("mode".to_string(), json!(effective_mode));
        m.insert("status".to_string(), json!(cls));
        log_entry(m);
        finish_claim();
        return Ok(make_reply(
            0,
            &format!("Issue #{issue_num} triaged as {cls}."),
            json!({
                "ok": true,
                "subcommand": "tick",
                "issue": issue_num,
                "mode": effective_mode,
                "status": cls,
                "strippedUntrustedComments": stripped_untrusted,
                "classification": cls_json,
                "question": stop_question,
            }),
            as_json,
        ));
    }

    let wt = match create_issue_worktree(
        input.cwd,
        issue_num,
        &cfg.base,
        None,
        Some(&cfg.hooks),
        false,
        input.env,
    ) {
        Ok(w) => w,
        Err(e) => {
            finish_claim();
            return Err((1, e, "worktree_failed".to_string()));
        }
    };

    let mut claim_record = claim.claim_record.clone();
    let mut round = 0i64;
    let mut prior_findings = Value::Null;
    let mut final_head: Option<String> = None;
    let mut final_changed: Vec<String> = Vec::new();
    let mut final_receipts: Option<GateReceipts> = None;
    let mut solve_summary = String::new();
    let mut early_reply: Option<AutopilotCommandReply> = None;

    while round <= cfg.max_repair_rounds {
        if let (Some(cid), Some(rec)) = (claim.comment_id.as_deref(), claim_record.as_ref()) {
            if let Ok(hb) = heartbeat_claim(
                &repo.owner,
                &repo.repo,
                cid,
                rec,
                Some(DEFAULT_LEASE_TTL_MS),
                input.now_override_ms,
                &cfg.trusted_users,
                gh,
            ) {
                if !hb.updated {
                    early_reply = Some(make_reply(
                        0,
                        &format!("Skipped #{issue_num}: claim lost ({}).", hb.reason),
                        json!({ "ok": true, "subcommand": "tick", "status": "skipped", "reason": "claim-lost", "issue": issue_num }),
                        as_json,
                    ));
                    break;
                }
                claim_record = hb.claim_record;
            }
        }
        let solve_payload = json!({
            "repo": repo.full_name,
            "base_branch": cfg.base,
            "protected_paths": cfg.protected_paths,
            "untrusted_script_globs": UNTRUSTED_SCRIPT_GLOBS,
            "recent_commits": recent_commits,
            "issue": issue_ctx,
            "spec_markdown": spec_markdown,
            "bundled_children": bundled_children,
            "repair_round": round,
            "prior_findings": prior_findings,
        });
        let s_res = match run_stage(
            input,
            "solve",
            "SOLVE.md",
            &wt.worktree_path,
            cfg,
            builder_name,
            false,
            &solve_payload,
            state_root,
        ) {
            Ok(r) => r,
            Err(e) => {
                prior_findings = json!({ "stage": "solve", "error": e });
                round += 1;
                continue;
            }
        };
        if !s_res.ok && s_res.failure.as_ref().is_some_and(|f| f.bucket == "outage") {
            let r = s_res
                .failure
                .as_ref()
                .map(|f| f.reason.as_str())
                .unwrap_or("outage");
            early_reply = Some(make_reply(
                0,
                &format!("Parked #{issue_num} at solve due to external outage ({r})."),
                json!({ "ok": true, "subcommand": "tick", "issue": issue_num, "status": "parked", "stage": "solve", "outage": s_res.failure }),
                as_json,
            ));
            break;
        }
        let Some(ref s_json) = s_res.json else {
            prior_findings = json!({ "stage": "solve", "error": "missing/non-object JSON" });
            round += 1;
            continue;
        };
        if s_json.get("outcome").and_then(Value::as_str) == Some("needs-person") {
            let q = s_json.get("question").cloned();
            let _ = upsert_workpad(
                gh,
                &repo.owner,
                &repo.repo,
                issue_num,
                &json!({ "mode": effective_mode, "stage": "solve", "status": "needs-person", "question": q }),
                &mut wp_comments,
            );
            early_reply = Some(make_reply(
                0,
                &format!("Issue #{issue_num} needs human input during SOLVE."),
                json!({ "ok": true, "subcommand": "tick", "issue": issue_num, "status": "needs-person", "stage": "solve", "question": q }),
                as_json,
            ));
            break;
        }
        solve_summary = s_json
            .get("summary")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let head_sha = read_git(
            &wt.worktree_path,
            &["rev-parse", "--verify", "HEAD"],
            input.env,
        )
        .unwrap_or_default()
        .trim()
        .to_string();
        if !is_sha40(&head_sha) || head_sha.eq_ignore_ascii_case(&wt.base_sha) {
            prior_findings = json!({ "stage": "solve", "error": "no_commits_produced" });
            round += 1;
            continue;
        }
        let diff_out = read_git(
            &wt.worktree_path,
            &[
                "diff",
                "--no-renames",
                "--name-only",
                "-z",
                &format!("origin/{}...HEAD", cfg.base),
            ],
            input.env,
        )
        .unwrap_or_default();
        let changed: Vec<String> = diff_out
            .split('\0')
            .filter(|s| !s.is_empty())
            .map(str::to_string)
            .collect();
        let verify = run_verify_gate(&RunVerifyGateOptions {
            worktree_path: &wt.worktree_path,
            base_ref: Some(&cfg.base),
            expected_head_sha: &head_sha,
            config: cfg,
            pdd_bin: input.pdd_bin,
            review_before_exec_approved: flag_bool(input.flags, &["reviewBeforeExecApproved"]),
            run_pdd_test: None,
            run_pdd_prove: None,
            timeout_ms: None,
            env: input.env,
            now_override_ms: input.now_override_ms,
            base_worktree_path: None,
        });
        if verify.review_before_exec_required {
            early_reply = Some(make_reply(
                0,
                &format!("Held #{issue_num}: review-before-exec required for script edits."),
                json!({ "ok": true, "subcommand": "tick", "issue": issue_num, "status": "review-before-exec-hold", "headSha": head_sha, "verifyReceipt": verify }),
                as_json,
            ));
            break;
        }
        if !verify.passed {
            prior_findings = json!({ "stage": "verify", "checks": verify.checks });
            round += 1;
            continue;
        }
        let brk_res = run_stage(
            input,
            "break-it",
            "BREAK-IT.md",
            &wt.worktree_path,
            cfg,
            builder_name,
            false,
            &json!({ "repo": repo.full_name, "issue": issue_ctx, "head_sha": head_sha, "changed_files": changed, "verify_receipt": verify }),
            state_root,
        );
        let Ok(brk) = brk_res else {
            prior_findings = json!({ "stage": "break-it", "error": "break_it_failed" });
            round += 1;
            continue;
        };
        if !brk.ok
            || brk
                .json
                .as_ref()
                .and_then(|j| j.get("verdict"))
                .and_then(Value::as_str)
                != Some("PASS")
        {
            prior_findings = json!({ "stage": "break-it", "findings": brk.json.as_ref().and_then(|j| j.get("findings")).cloned().unwrap_or_else(|| json!([])) });
            round += 1;
            continue;
        }
        let probed;
        let avail_ref = match input.available_providers {
            Some(a) => Some(a),
            None if input.stage_runner.is_none() => {
                probed = probe_available_providers(cfg, input.env);
                (!probed.is_empty()).then_some(probed.as_slice())
            }
            None => None,
        };
        let rev_sel = match select_reviewer_provider(
            cfg,
            Some(builder_name),
            Some(effective_mode),
            None,
            avail_ref,
        ) {
            Ok(s) => s,
            Err(e) => {
                let _ = remove_issue_worktree(
                    input.cwd,
                    &wt.worktree_path,
                    None,
                    Some(&cfg.hooks),
                    input.env,
                );
                finish_claim();
                return Err((1, e.message, e.code));
            }
        };
        let rev_res = run_stage(
            input,
            "review",
            "REVIEW.md",
            &wt.worktree_path,
            cfg,
            &rev_sel.reviewer_name,
            true,
            &json!({ "repo": repo.full_name, "issue": issue_ctx, "head_sha": head_sha, "changed_files": changed, "verify_receipt": verify, "break_it_receipt": brk.json }),
            state_root,
        );
        let Ok(rev) = rev_res else {
            prior_findings = json!({ "stage": "review", "error": "review_failed" });
            round += 1;
            continue;
        };
        let must_fix = rev
            .json
            .as_ref()
            .and_then(|j| j.get("must_fix"))
            .and_then(Value::as_array)
            .cloned();
        let advisory = rev
            .json
            .as_ref()
            .and_then(|j| j.get("advisory"))
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        if !rev.ok
            || rev
                .json
                .as_ref()
                .and_then(|j| j.get("verdict"))
                .and_then(Value::as_str)
                != Some("PASS")
            || must_fix
                .as_ref()
                .is_none_or(|mf| !mf.is_empty() || mf.len() + advisory.len() > 7)
        {
            prior_findings = json!({ "stage": "review", "must_fix": must_fix.unwrap_or_default() });
            round += 1;
            continue;
        }
        final_head = Some(head_sha.clone());
        final_changed = changed;
        final_receipts = Some(GateReceipts {
            verify,
            break_it: BreakItReceipt {
                head_sha: head_sha.clone(),
                passed: true,
            },
            review: ReviewReceipt {
                head_sha,
                passed: true,
                verdict: Some("PASS".to_string()),
                must_fix: Vec::new(),
                advisory,
                cross_family: rev_sel.cross_family,
            },
        });
        break;
    }

    let reply = if let Some(early) = early_reply {
        Ok(early)
    } else if let (Some(head_sha), Some(receipts)) = (final_head, final_receipts) {
        let pr_res = open_or_update_pr(
            gh,
            repo,
            &wt.branch_name,
            &cfg.base,
            &chosen_issue,
            &work_mode,
            &bundled_children,
            &final_changed,
            &solve_summary,
            &receipts.verify,
            &wt.worktree_path,
            input.env,
        );
        match pr_res {
            Ok((pr_num, pr_url)) => {
                let mut eff_cfg = cfg.clone();
                eff_cfg.mode = effective_mode.to_string();
                let merge_res = execute_merge_gate(
                    &ExecuteMergeGateInput {
                        owner: &repo.owner,
                        repo: &repo.repo,
                        pr_number: pr_num,
                        expected_head_sha: &head_sha,
                        base_branch: &cfg.base,
                        config: &eff_cfg,
                        receipts: Some(&receipts),
                        changed_files: Some(&final_changed),
                        checks: None,
                        unresolved_threads: None,
                        breaker_active: breaker.active,
                        flake_reruns_used: None,
                        merge_queue_enabled: None,
                        allow_squash_merge: None,
                        allow_merge_commit: None,
                    },
                    gh,
                );
                let _ = upsert_workpad(
                    gh,
                    &repo.owner,
                    &repo.repo,
                    issue_num,
                    &json!({
                        "mode": effective_mode,
                        "stage": "merge-gate",
                        "status": merge_res.action,
                        "bundledChildren": bundled_children,
                        "protectedHold": merge_res.matched_protected_paths,
                        "prUrl": pr_url,
                        "prNumber": pr_num,
                        "headSha": head_sha,
                        "checks": "verify + break-it + review PASS",
                    }),
                    &mut wp_comments,
                );
                let mut m = Map::new();
                m.insert("event".to_string(), json!("tick"));
                m.insert("issue".to_string(), json!(issue_num));
                m.insert("prNumber".to_string(), json!(pr_num));
                m.insert("headSha".to_string(), json!(head_sha));
                m.insert("mergeAction".to_string(), json!(merge_res.action));
                m.insert("executed".to_string(), json!(merge_res.executed));
                log_entry(m);
                Ok(make_reply(
                    0,
                    &format!(
                        "Tick #{issue_num} complete: PR #{pr_num} -> {} ({}).",
                        merge_res.action, merge_res.reason
                    ),
                    json!({
                        "ok": true,
                        "subcommand": "tick",
                        "issue": issue_num,
                        "mode": effective_mode,
                        "status": merge_res.action,
                        "pr": { "number": pr_num, "url": pr_url },
                        "headSha": head_sha,
                        "mergeGate": merge_res,
                        "repairRoundsUsed": round,
                    }),
                    as_json,
                ))
            }
            Err(e) => Err((1, e, "pr_failed".to_string())),
        }
    } else {
        Ok(make_reply(
            0,
            &format!("Repair rounds exhausted for #{issue_num} ({round})."),
            json!({ "ok": true, "subcommand": "tick", "issue": issue_num, "status": "repair-exhausted", "repairRoundsUsed": round }),
            as_json,
        ))
    };

    let _ = remove_issue_worktree(
        input.cwd,
        &wt.worktree_path,
        None,
        Some(&cfg.hooks),
        input.env,
    );
    finish_claim();
    reply
}
