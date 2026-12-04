//! PR shepherding (`LAND.md`) for open Autopilot pull requests.

use crate::claims::{
    claim_issue, filter_trusted_comments, release_claim, GhClient, PinnedRepo, DEFAULT_LEASE_TTL_MS,
};
use crate::cli_helpers::{
    default_machine_id, fmt_comments, has_label, make_reply, push_work_branch, read_git, run_stage,
    upsert_workpad, AutopilotCommandInput, AutopilotCommandReply,
};
use crate::ledger::{append_ledger_entry, should_skip_handled_issue};
use crate::parallel::HeadroomReport;
use crate::runner::{create_issue_worktree, remove_issue_worktree};
use crate::verify_gate::is_sha40;
use crate::workflow::WorkflowConfig;
use serde_json::{json, Map, Value};
use std::path::Path;
use uuid::Uuid;

const PR_THREADS_QUERY: &str = "query($owner:String!,$repo:String!,$number:Int!){repository(owner:$owner,name:$repo){pullRequest(number:$number){reviewThreads(first:100){pageInfo{hasNextPage} nodes{id isResolved comments(first:100){pageInfo{hasNextPage} nodes{author{login} body}}}}}}}";
const LAND_FAIL_CONCLUSIONS: &[&str] = &[
    "failure",
    "timed_out",
    "action_required",
    "startup_failure",
    "cancelled",
];

#[allow(clippy::too_many_arguments)]
pub(super) fn shepherd_open_pr(
    input: &AutopilotCommandInput<'_>,
    gh: &dyn GhClient,
    repo: &PinnedRepo,
    cfg: &WorkflowConfig,
    builder_name: &str,
    effective_mode: &str,
    dry_run: bool,
    state_root: &Path,
    as_json: bool,
    eval_headroom: &dyn Fn() -> HeadroomReport,
) -> Option<Result<AutopilotCommandReply, (i32, String, String)>> {
    if crate::cli_helpers::no_pr(input) {
        return None;
    }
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

        let hr = eval_headroom();
        if !hr.can_spawn {
            let mut m = Map::new();
            m.insert("event".to_string(), json!("tick"));
            m.insert("stage".to_string(), json!("land"));
            m.insert("prNumber".to_string(), json!(pr_num));
            m.insert("status".to_string(), json!("throttled"));
            m.insert("mode".to_string(), json!(effective_mode));
            m.insert("reasons".to_string(), json!(hr.reasons));
            m.insert("prunedWorktrees".to_string(), json!(hr.pruned_worktrees));
            let _ = append_ledger_entry(
                Some(state_root),
                &repo.full_name,
                &m,
                input.now_override_ms,
                input.env,
                &[],
            );
            return Some(Ok(make_reply(
                0,
                &format!("Throttled LAND PR #{pr_num}: {}.", hr.reasons.join("; ")),
                json!({
                    "ok": true,
                    "subcommand": "tick",
                    "stage": "land",
                    "prNumber": pr_num,
                    "mode": effective_mode,
                    "status": "throttled",
                    "reasons": hr.reasons,
                    "prunedWorktrees": hr.pruned_worktrees,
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
        let land_res = (|| {
            if !wt.base_sha.eq_ignore_ascii_case(&pr_sha) {
                return Err((
                    1,
                    "PR head changed before LAND could run.".into(),
                    "land_stale_head".into(),
                ));
            }
            let result = run_stage(
                input,
                "land",
                "LAND.md",
                &wt.worktree_path,
                cfg,
                builder_name,
                false,
                &payload,
                state_root,
                None,
            )
            .map_err(|e| (1, e, "stage_error".into()))?;
            let mut published_head = pr_sha.clone();
            if result.ok
                && result.json.as_ref().is_some_and(|value| {
                    value.is_object()
                        && value.get("outcome").and_then(Value::as_str) != Some("needs-person")
                })
            {
                let head = read_git(
                    &wt.worktree_path,
                    &["rev-parse", "--verify", "HEAD"],
                    input.env,
                )
                .map_err(|e| (1, e, "land_publish_failed".into()))?;
                let head = head.trim();
                if !head.eq_ignore_ascii_case(&pr_sha) {
                    read_git(
                        &wt.worktree_path,
                        &["merge-base", "--is-ancestor", &pr_sha, head],
                        input.env,
                    )
                    .map_err(|_| {
                        (
                            1,
                            "LAND repair rewrote the PR's published history.".into(),
                            "land_publish_failed".into(),
                        )
                    })?;
                    push_work_branch(&wt.worktree_path, &head_ref, &cfg.base, input.env)
                        .map_err(|e| (1, e, "land_publish_failed".into()))?;
                    published_head = head.into();
                }
            }
            Ok((result, published_head))
        })();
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

        let (land_res, published_head) = match land_res {
            Ok(result) => result,
            Err(error) => return Some(Err(error)),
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
        } else if ok_json {
            "PR shepherded (merge gate runs separately)."
        } else {
            "LAND did not complete."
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
                "headSha": published_head,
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
        le.insert("headSha".to_string(), json!(published_head));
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
                "headSha": published_head,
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
