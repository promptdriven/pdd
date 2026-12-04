//! Autopilot tick loop, batch triage (#3811), and parallel worktree scheduler (#3816)
//! matching `src/autopilot/cli-and-ledger.mjs` and `src/autopilot/parallel-scheduler.mjs`.

mod shepherd;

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
use crate::parallel::{
    default_worktree_root_for, evaluate_machine_headroom_ext, evaluate_machine_headroom_with_obs,
    extract_touched_files, has_file_conflict, prune_stale_worktrees, read_active_workers,
    register_active_worker, resolve_limits_for_repo, select_tick_candidates,
    unregister_active_worker, ActiveWorkerRecord, HeadroomEvalOptions, HeadroomReport,
    MachineObservation, ResourceLimits, WorkerScope,
};
use crate::providers::select_reviewer_provider;
use crate::runner::{create_issue_worktree, remove_issue_worktree, StageRunResult};
use crate::verify_gate::{is_sha40, run_verify_gate, RunVerifyGateOptions, UNTRUSTED_SCRIPT_GLOBS};
use crate::workflow::{load_workflow, WorkflowConfig, WorkflowHooks};
use pdd_infra::fs_safe::short_hash;
use serde_json::{json, Map, Value};
use shepherd::shepherd_open_pr;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::mpsc;
use std::time::{SystemTime, UNIX_EPOCH};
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
    let go = input.subcommand == "go";
    let issue = if go {
        input.args.first().map(String::as_str)
    } else {
        flag_str(input.flags, &["issue"])
    };
    let req_issue = match issue {
        Some(raw) => Some(
            parse_int_flag(raw, 1, 1_000_000_000, "--issue")
                .map_err(|(c, m)| (c, m, "invalid_flag".to_string()))?,
        ),
        None => None,
    };
    let settings = crate::machine_config::machine_settings(input)
        .map_err(|e| (2, e, "invalid_machine_config".into()))?;
    let repo =
        resolve_pinned_repo(input.cwd).map_err(|e| (1, e, "invalid_pinned_repo".to_string()))?;
    if !go && input.gh.is_none() && input.stage_runner.is_none() {
        crate::triage::refresh_origin_base(input)
            .map_err(|message| (1, message, "base_fetch_failed".into()))?;
    }
    let mut wf = load_workflow(input.cwd, input.base_ref).map_err(|e| (2, e.message, e.code))?;
    crate::machine_config::configure_workflow(&mut wf, settings.as_ref());
    crate::machine_config::ensure_bundled_provider(input, &wf, settings.as_ref())
        .map_err(|message| (2, message, "invalid_provider".into()))?;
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
    let lock_ttl = if go
        || dry_run
        || wf.source == "bundled"
        || (wf.config.local_build.enabled && crate::cli_helpers::no_pr(input))
    {
        i64::MAX
    } else {
        wf.config.timeout_minutes.max(30) * 60_000
    };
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
        settings.as_ref(),
        wf.source == "bundled",
        req_issue,
        dry_run,
        as_json,
    );
    let _ = release_local_tick_lock(&lock);
    result
}

struct ActiveWorkerCleanup<'a> {
    state_root: &'a Path,
    repo_key: &'a str,
    issue_num: u64,
    cwd: &'a Path,
    wt_root: &'a Path,
    hooks: &'a WorkflowHooks,
    env: &'a BTreeMap<String, String>,
    worktree_path: Option<PathBuf>,
}

impl Drop for ActiveWorkerCleanup<'_> {
    fn drop(&mut self) {
        if let Some(ref wt_path) = self.worktree_path {
            let _ = remove_issue_worktree(
                self.cwd,
                wt_path,
                Some(self.wt_root),
                Some(self.hooks),
                self.env,
            );
        }
        unregister_active_worker(self.state_root, self.repo_key, self.issue_num);
    }
}

struct CandidateEntry {
    issue: Value,
    issue_num: u64,
    bundled_children: Vec<u64>,
    comments: Option<(Vec<Value>, usize)>,
    pre_cls: Option<StageRunResult>,
    touched_files: Vec<String>,
}

fn with_reviewer_selection(
    mut reply: AutopilotCommandReply,
    selection: Option<&str>,
    as_json: bool,
) -> AutopilotCommandReply {
    if let Some(selection) = selection {
        if let Some(Value::Object(payload)) = reply.json.as_mut() {
            payload.insert("reviewerSelection".into(), json!(selection));
            if as_json {
                let body = serde_json::to_string_pretty(payload).unwrap_or_default();
                if reply.exit_code == 0 {
                    reply.stdout = body;
                } else {
                    reply.stderr = body;
                }
            }
        }
        if !as_json {
            let stream = if reply.exit_code == 0 {
                &mut reply.stdout
            } else {
                &mut reply.stderr
            };
            stream.push('\n');
            stream.push_str(selection);
        }
    }
    reply
}

struct CandidateOutcome {
    reply: AutopilotCommandReply,
    is_triage_item: bool,
    claim_skipped: bool,
    triage_summary: Option<Value>,
    outage: bool,
}

enum EligibilityCheck {
    Eligible(Box<CandidateEntry>),
    NotEligible,
    ExplicitSkip(AutopilotCommandReply),
}

struct TickCtx<'a> {
    input: &'a AutopilotCommandInput<'a>,
    gh: &'a dyn GhClient,
    state_root: &'a Path,
    cfg: &'a WorkflowConfig,
    repo: &'a PinnedRepo,
    builder_name: &'a str,
    breaker: &'a BreakerState,
    effective_mode: &'a str,
    limits: ResourceLimits,
    wt_root: PathBuf,
    dry_run: bool,
    no_pr: bool,
    startup_pruned: Vec<String>,
    as_json: bool,
}

fn current_epoch_ms(override_ms: Option<i64>) -> i64 {
    override_ms.unwrap_or_else(|| {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_millis() as i64)
            .unwrap_or(0)
    })
}

fn log_tick_entry(ctx: &TickCtx<'_>, mut entry: Map<String, Value>) {
    if ctx.no_pr {
        entry.insert("event".into(), json!("tick-local"));
    }
    let _ = append_ledger_entry(
        Some(ctx.state_root),
        &ctx.repo.full_name,
        &entry,
        ctx.input.now_override_ms,
        ctx.input.env,
        &[],
    );
}

fn eval_tick_headroom(
    ctx: &TickCtx<'_>,
    active_workers: usize,
    extra_active_paths: &[PathBuf],
    quota_backoff_until_ms: i64,
) -> HeadroomReport {
    let reg = read_active_workers(ctx.state_root, &ctx.repo.full_name);
    let mut active_paths: Vec<PathBuf> = extra_active_paths.to_vec();
    for w in &reg {
        if !w.worktree_path.is_empty() {
            let p = PathBuf::from(&w.worktree_path);
            if !active_paths.contains(&p) {
                active_paths.push(p);
            }
        }
    }
    let now_ms = current_epoch_ms(ctx.input.now_override_ms);
    if ctx.input.stage_runner.is_some() || ctx.input.gh.is_some() {
        // Matches JS parallel-scheduler.mjs:215-218: mocked test runners observe deterministic healthy
        // host resources (64 GB RAM, 256 GB disk, 0.5 load) so busy CI runners never flake, while
        // explicit resource limit overrides (e.g. --min-free-ram-gb / --min-free-disk-gb / --max-cpu-load)
        // still exercise real throttling and real stale-worktree pruning.
        let gib = 1024.0 * 1024.0 * 1024.0;
        let obs = MachineObservation {
            free_ram_bytes: Some(64.0 * gib),
            free_disk_bytes: Some(256.0 * gib),
            cpu_load: Some(0.5),
            cpu_count: Some(8),
            pressure_level: Some(0),
        };
        let mut pruned = ctx.startup_pruned.clone();
        if 256.0 < ctx.limits.min_free_disk_gb {
            pruned.extend(
                prune_stale_worktrees(ctx.input.cwd, &ctx.wt_root, &active_paths, ctx.input.env)
                    .pruned,
            );
        }
        return evaluate_machine_headroom_with_obs(
            &obs,
            &ctx.limits,
            active_workers,
            quota_backoff_until_ms,
            now_ms,
            pruned,
        );
    }
    let mut report = evaluate_machine_headroom_ext(&HeadroomEvalOptions {
        cwd: ctx.input.cwd,
        worktree_root: &ctx.wt_root,
        limits: &ctx.limits,
        active_workers,
        active_paths: &active_paths,
        allow_prune: true,
        quota_backoff_until_ms,
        now_ms,
        env: ctx.input.env,
    });
    report
        .pruned_worktrees
        .extend(ctx.startup_pruned.iter().cloned());
    report
}

fn reply_json_value(reply: &AutopilotCommandReply, issue_num: u64) -> Value {
    reply
        .json
        .clone()
        .unwrap_or_else(|| json!({ "ok": reply.exit_code == 0, "issue": issue_num }))
}

fn check_candidate_eligibility(
    ctx: &TickCtx<'_>,
    cand: &Value,
    bundles: &[Value],
    open_nums: &[u64],
    req_issue: Option<u64>,
) -> Result<EligibilityCheck, (i32, String, String)> {
    let num = cand.get("number").and_then(Value::as_u64).unwrap_or(0);
    let b_info = resolve_bundle_claim(num, bundles, open_nums);
    if b_info.skip_as_bundled_child {
        if req_issue.is_some() {
            return Ok(EligibilityCheck::ExplicitSkip(make_reply(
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
                ctx.as_json,
            )));
        }
        return Ok(EligibilityCheck::NotEligible);
    }
    let blk = fetch_blocked_by(&ctx.repo.owner, &ctx.repo.repo, num, ctx.gh);
    if blk.blocked {
        if req_issue.is_some() {
            return Ok(EligibilityCheck::ExplicitSkip(make_reply(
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
                ctx.as_json,
            )));
        }
        return Ok(EligibilityCheck::NotEligible);
    }
    let comments = if req_issue.is_none() {
        let raw_c = ctx
            .gh
            .rest(
                "GET",
                &format!(
                    "repos/{}/{}/issues/{num}/comments?per_page=100",
                    ctx.repo.owner, ctx.repo.repo
                ),
                None,
            )
            .map_err(|e| (1, e.message, e.code))?;
        let filt = filter_trusted_comments(
            &ctx.repo.owner,
            &ctx.repo.repo,
            raw_c.as_array().map(Vec::as_slice).unwrap_or(&[]),
            &ctx.cfg.trusted_users,
            ctx.gh,
        );
        if should_skip_handled_issue(&filt.trusted_comments) {
            return Ok(EligibilityCheck::NotEligible);
        }
        Some((filt.trusted_comments, filt.stripped_count))
    } else {
        None
    };
    Ok(EligibilityCheck::Eligible(Box::new(CandidateEntry {
        issue: cand.clone(),
        issue_num: num,
        bundled_children: b_info.bundled_children,
        comments,
        pre_cls: None,
        touched_files: Vec::new(),
    })))
}

fn load_entry_comments(
    ctx: &TickCtx<'_>,
    entry: &mut CandidateEntry,
) -> Result<(Vec<Value>, usize), (i32, String, String)> {
    if let Some(pair) = entry.comments.clone() {
        return Ok(pair);
    }
    let raw_c = ctx
        .gh
        .rest(
            "GET",
            &format!(
                "repos/{}/{}/issues/{}/comments?per_page=100",
                ctx.repo.owner, ctx.repo.repo, entry.issue_num
            ),
            None,
        )
        .map_err(|e| (1, e.message, e.code))?;
    let filt = filter_trusted_comments(
        &ctx.repo.owner,
        &ctx.repo.repo,
        raw_c.as_array().map(Vec::as_slice).unwrap_or(&[]),
        &ctx.cfg.trusted_users,
        ctx.gh,
    );
    let pair = (filt.trusted_comments, filt.stripped_count);
    entry.comments = Some(pair.clone());
    Ok(pair)
}

fn classify_candidate(
    ctx: &TickCtx<'_>,
    entry: &mut CandidateEntry,
    repo_files: &[String],
    repo_files_truncated: bool,
    recent_commits: &[String],
) -> Result<StageRunResult, (i32, String, String)> {
    let (wp_comments, _) = load_entry_comments(ctx, entry)?;
    let issue_ctx = json!({
        "number": entry.issue_num,
        "title": entry.issue.get("title").and_then(Value::as_str).unwrap_or(""),
        "body": entry.issue.get("body").and_then(Value::as_str).unwrap_or(""),
        "bundled_children": entry.bundled_children,
        "trusted_comments": fmt_comments(&wp_comments),
    });
    let triage_payload = json!({
        "repo": ctx.repo.full_name,
        "base_branch": ctx.cfg.base,
        "repo_files": repo_files,
        "repo_files_truncated": repo_files_truncated,
        "recent_commits": recent_commits,
        "issue": issue_ctx,
    });
    let cls_res = run_stage(
        ctx.input,
        "classify",
        "ISSUE-CLASSIFIER.md",
        ctx.input.cwd,
        ctx.cfg,
        ctx.builder_name,
        true,
        &triage_payload,
        ctx.state_root,
    )
    .map_err(|e| (1, e, "classify_failed".to_string()))?;
    entry.touched_files = extract_touched_files(cls_res.json.as_ref(), None);
    Ok(cls_res)
}

fn process_candidate(
    ctx: &TickCtx<'_>,
    mut entry: CandidateEntry,
    parallel_mode: bool,
    repo_files: &[String],
    repo_files_truncated: bool,
    recent_commits: &[String],
) -> Result<CandidateOutcome, (i32, String, String)> {
    let input = ctx.input;
    let gh = ctx.gh;
    let state_root = ctx.state_root;
    let cfg = ctx.cfg;
    let repo = ctx.repo;
    let builder_name = ctx.builder_name;
    let breaker = ctx.breaker;
    let effective_mode = ctx.effective_mode;
    let dry_run = ctx.dry_run;
    let as_json = ctx.as_json;
    let log_entry = |m: Map<String, Value>| log_tick_entry(ctx, m);

    let issue_num = entry.issue_num;
    let (mut wp_comments, stripped_untrusted) = load_entry_comments(ctx, &mut entry)?;
    let chosen_issue = entry.issue.clone();
    let bundled_children = entry.bundled_children.clone();
    let issue_ctx = json!({
        "number": issue_num,
        "title": chosen_issue.get("title").and_then(Value::as_str).unwrap_or(""),
        "body": chosen_issue.get("body").and_then(Value::as_str).unwrap_or(""),
        "bundled_children": bundled_children,
        "trusted_comments": fmt_comments(&wp_comments),
    });
    let triage_payload = json!({
        "repo": repo.full_name,
        "base_branch": cfg.base,
        "repo_files": repo_files,
        "repo_files_truncated": repo_files_truncated,
        "recent_commits": recent_commits,
        "issue": issue_ctx,
    });

    let cls_res = match entry.pre_cls.take() {
        Some(pre) => pre,
        None => run_stage(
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
        .map_err(|e| (1, e, "classify_failed".to_string()))?,
    };
    let cls_outage = !cls_res.ok
        && cls_res
            .failure
            .as_ref()
            .is_some_and(|f| f.bucket == "outage");
    let cls_json = cls_res.json.as_ref();
    let cls_val = cls_json
        .and_then(|j| j.get("class"))
        .and_then(Value::as_str);
    let mode_val = cls_json.and_then(|j| j.get("mode")).and_then(Value::as_str);
    if !cls_res.ok
        || cls_val.is_none_or(|c| !CLASSIFIER_CLASSES.contains(&c))
        || mode_val.is_none_or(|m| !CLASSIFIER_MODES.contains(&m))
    {
        return Ok(CandidateOutcome {
            reply: make_reply(
                1,
                "Invalid ISSUE-CLASSIFIER result",
                json!({ "ok": false, "subcommand": "tick", "stage": "classify", "issue": issue_num, "error": "invalid_classifier_result", "outage": cls_outage }),
                as_json,
            ),
            is_triage_item: false,
            claim_skipped: false,
            triage_summary: None,
            outage: cls_outage,
        });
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
        let beef_outage = !b_res.ok && b_res.failure.as_ref().is_some_and(|f| f.bucket == "outage");
        let b_out = b_res
            .json
            .as_ref()
            .and_then(|j| j.get("outcome"))
            .and_then(Value::as_str);
        if !b_res.ok || !matches!(b_out, Some("ready" | "needs-person")) {
            return Ok(CandidateOutcome {
                reply: make_reply(
                    1,
                    "Invalid ISSUE-BEEFER result",
                    json!({ "ok": false, "subcommand": "tick", "stage": "beef", "issue": issue_num, "error": "invalid_beefer_result", "outage": beef_outage }),
                    as_json,
                ),
                is_triage_item: false,
                claim_skipped: false,
                triage_summary: None,
                outage: beef_outage,
            });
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

    let touched_files = extract_touched_files(cls_json, beef_json.as_ref());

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
        let summary = json!({ "issue": issue_num, "status": "out-of-scope", "reason": reason });
        return Ok(CandidateOutcome {
            reply: make_reply(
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
            ),
            is_triage_item: true,
            claim_skipped: false,
            triage_summary: Some(summary),
            outage: false,
        });
    }

    if dry_run {
        return Ok(CandidateOutcome {
            reply: make_reply(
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
            ),
            is_triage_item: cls != "ready",
            claim_skipped: false,
            triage_summary: (cls != "ready").then(|| json!({ "issue": issue_num, "status": cls })),
            outage: false,
        });
    }

    if parallel_mode && beef_json.is_some() && cls == "ready" {
        let other_scopes: Vec<WorkerScope> = read_active_workers(state_root, &repo.full_name)
            .into_iter()
            .filter(|w| w.issue != issue_num)
            .map(|w| WorkerScope {
                issue: Some(w.issue),
                touched_files: w.touched_files,
                worktree_path: Some(w.worktree_path),
            })
            .collect();
        let bc = has_file_conflict(&touched_files, &other_scopes);
        if bc.conflict {
            return Ok(CandidateOutcome {
                reply: make_reply(
                    0,
                    &format!(
                        "Deferred #{issue_num}: beefer scope overlaps active worker #{}.",
                        bc.conflicting_issue.unwrap_or(0)
                    ),
                    json!({
                        "ok": true,
                        "subcommand": "tick",
                        "status": "deferred-conflict",
                        "issue": issue_num,
                        "conflict": bc,
                    }),
                    as_json,
                ),
                is_triage_item: false,
                claim_skipped: false,
                triage_summary: None,
                outage: false,
            });
        }
    }

    if cls == "ready" && !parallel_mode {
        let active_now = read_active_workers(state_root, &repo.full_name);
        let hr = eval_tick_headroom(ctx, active_now.len(), &[], 0);
        if !hr.can_spawn {
            let mut m = Map::new();
            m.insert("event".to_string(), json!("tick"));
            m.insert("issue".to_string(), json!(issue_num));
            m.insert("status".to_string(), json!("throttled"));
            m.insert("mode".to_string(), json!(effective_mode));
            m.insert("reasons".to_string(), json!(hr.reasons));
            m.insert("prunedWorktrees".to_string(), json!(hr.pruned_worktrees));
            log_entry(m);
            return Ok(CandidateOutcome {
                reply: make_reply(
                    0,
                    &format!("Throttled #{issue_num}: {}.", hr.reasons.join("; ")),
                    json!({
                        "ok": true,
                        "subcommand": "tick",
                        "status": "throttled",
                        "issue": issue_num,
                        "mode": effective_mode,
                        "limits": ctx.limits,
                        "reasons": hr.reasons,
                        "headroom": hr,
                        "prunedWorktrees": hr.pruned_worktrees,
                    }),
                    as_json,
                ),
                is_triage_item: false,
                claim_skipped: false,
                triage_summary: None,
                outage: false,
            });
        }
    }

    let coordinator_id = Uuid::new_v4().to_string();
    let machine = default_machine_id();
    let claim = if ctx.no_pr {
        None
    } else {
        Some(
            claim_issue(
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
            .map_err(|e| (1, e, "claim_failed".to_string()))?,
        )
    };
    if let Some(claim) = claim.as_ref().filter(|claim| !claim.claimed) {
        return Ok(CandidateOutcome {
            reply: make_reply(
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
            ),
            is_triage_item: false,
            claim_skipped: true,
            triage_summary: None,
            outage: false,
        });
    }

    let finish_claim = || {
        let Some(claim) = &claim else { return };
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
        if !ctx.no_pr {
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
        }
        let mut m = Map::new();
        m.insert("event".to_string(), json!("tick"));
        m.insert("issue".to_string(), json!(issue_num));
        m.insert("mode".to_string(), json!(effective_mode));
        m.insert("status".to_string(), json!(cls));
        log_entry(m);
        finish_claim();
        let summary = json!({ "issue": issue_num, "status": cls });
        return Ok(CandidateOutcome {
            reply: make_reply(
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
            ),
            is_triage_item: true,
            claim_skipped: false,
            triage_summary: Some(summary),
            outage: false,
        });
    }

    let started_at = format!("{}", current_epoch_ms(input.now_override_ms));
    let predicted_wt = ctx.wt_root.join(format!("issue-{issue_num}"));
    register_active_worker(
        state_root,
        &repo.full_name,
        ActiveWorkerRecord {
            issue: issue_num,
            pid: std::process::id(),
            worktree_path: predicted_wt.to_string_lossy().into_owned(),
            started_at: started_at.clone(),
            touched_files: touched_files.clone(),
        },
    );
    let mut worker_guard = ActiveWorkerCleanup {
        state_root,
        repo_key: &repo.full_name,
        issue_num,
        cwd: input.cwd,
        wt_root: &ctx.wt_root,
        hooks: &cfg.hooks,
        env: input.env,
        worktree_path: None,
    };

    let wt = match create_issue_worktree(
        input.cwd,
        issue_num,
        &cfg.base,
        Some(&ctx.wt_root),
        Some(&cfg.hooks),
        false,
        input.env,
    ) {
        Ok(w) => w,
        Err(e) => {
            drop(worker_guard);
            finish_claim();
            return Err((1, e, "worktree_failed".to_string()));
        }
    };
    worker_guard.worktree_path = Some(wt.worktree_path.clone());
    register_active_worker(
        state_root,
        &repo.full_name,
        ActiveWorkerRecord {
            issue: issue_num,
            pid: std::process::id(),
            worktree_path: wt.worktree_path.to_string_lossy().into_owned(),
            started_at,
            touched_files,
        },
    );

    let mut claim_record = claim.as_ref().and_then(|claim| claim.claim_record.clone());
    let mut round = 0i64;
    let mut prior_findings = Value::Null;
    let mut final_head: Option<String> = None;
    let mut final_changed: Vec<String> = Vec::new();
    let mut final_receipts: Option<GateReceipts> = None;
    let mut reviewer_selection = None;
    let mut solve_summary = String::new();
    let mut early_reply: Option<AutopilotCommandReply> = None;

    while round <= cfg.max_repair_rounds {
        if let (Some(cid), Some(rec)) = (
            claim.as_ref().and_then(|claim| claim.comment_id.as_deref()),
            claim_record.as_ref(),
        ) {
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
            if !ctx.no_pr {
                let _ = upsert_workpad(
                    gh,
                    &repo.owner,
                    &repo.repo,
                    issue_num,
                    &json!({ "mode": effective_mode, "stage": "solve", "status": "needs-person", "question": q }),
                    &mut wp_comments,
                );
            }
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
        reviewer_selection = Some(rev_sel.description(&cfg.providers.reviewer));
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
        if ctx.no_pr {
            if let Value::Object(entry) =
                json!({"issue": issue_num, "status": "verified-local", "headSha": head_sha})
            {
                log_entry(entry);
            }
            drop(worker_guard);
            return Ok(CandidateOutcome {
                reply: with_reviewer_selection(
                    make_reply(
                        0,
                        &format!("Local verification completed for #{issue_num}."),
                        json!({"ok": true, "status": "verified-local", "issue": issue_num, "headSha": head_sha}),
                        as_json,
                    ),
                    reviewer_selection.as_deref(),
                    as_json,
                ),
                is_triage_item: false,
                claim_skipped: false,
                triage_summary: None,
                outage: false,
            });
        }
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

    drop(worker_guard);
    finish_claim();
    reply.map(|rep| {
        let rep = with_reviewer_selection(rep, reviewer_selection.as_deref(), as_json);
        let outage = rep
            .json
            .as_ref()
            .and_then(|j| j.get("outage"))
            .and_then(Value::as_bool)
            .unwrap_or(false);
        CandidateOutcome {
            reply: rep,
            is_triage_item: false,
            claim_skipped: false,
            triage_summary: None,
            outage,
        }
    })
}

enum ParallelTickResult {
    Reply(AutopilotCommandReply),
    NoReady(AutopilotCommandReply),
}

fn execute_parallel_tick(
    ctx: &TickCtx<'_>,
    eligible: Vec<CandidateEntry>,
    repo_files: &[String],
    repo_files_truncated: bool,
    recent_commits: &[String],
    triaged_out: &mut Vec<Value>,
) -> Result<ParallelTickResult, (i32, String, String)> {
    let mut ready_items: Vec<CandidateEntry> = Vec::new();
    let mut other_items: Vec<CandidateEntry> = Vec::new();
    let mut preflight_outage = false;

    for mut entry in eligible {
        let cls_res = classify_candidate(
            ctx,
            &mut entry,
            repo_files,
            repo_files_truncated,
            recent_commits,
        )?;
        let cls_name = cls_res
            .json
            .as_ref()
            .and_then(|j| j.get("class"))
            .and_then(Value::as_str);
        let is_outage = !cls_res.ok
            && cls_res
                .failure
                .as_ref()
                .is_some_and(|f| f.bucket == "outage");
        let is_ready = cls_res.ok && matches!(cls_name, Some("ready" | "needs-beef"));
        entry.pre_cls = Some(cls_res);
        if is_ready {
            ready_items.push(entry);
        } else {
            other_items.push(entry);
            if is_outage {
                preflight_outage = true;
                break;
            }
        }
    }

    let mut other_outcomes: Vec<Value> = Vec::new();
    let mut last_other_reply: Option<AutopilotCommandReply> = None;
    for entry in other_items {
        let issue_num = entry.issue_num;
        let out = process_candidate(
            ctx,
            entry,
            false,
            repo_files,
            repo_files_truncated,
            recent_commits,
        )?;
        if let Some(ts) = out.triage_summary {
            triaged_out.push(ts);
        }
        other_outcomes.push(reply_json_value(&out.reply, issue_num));
        last_other_reply = Some(out.reply);
    }

    if ready_items.is_empty() {
        if other_outcomes.len() == 1 {
            if let Some(rep) = last_other_reply {
                return Ok(ParallelTickResult::NoReady(rep));
            }
        }
        let all_failed = !other_outcomes.is_empty()
            && other_outcomes
                .iter()
                .all(|o| o.get("ok").and_then(Value::as_bool) == Some(false));
        let mut m = Map::new();
        m.insert("event".to_string(), json!("tick-parallel"));
        m.insert("mode".to_string(), json!(ctx.effective_mode));
        m.insert("completed".to_string(), json!(other_outcomes.len()));
        m.insert("deferred".to_string(), json!(0));
        m.insert("throttled".to_string(), json!(0));
        m.insert(
            "quotaBackoffs".to_string(),
            json!(usize::from(preflight_outage)),
        );
        log_tick_entry(ctx, m);
        return Ok(ParallelTickResult::NoReady(make_reply(
            if all_failed { 1 } else { 0 },
            &format!(
                "Triaged {} issue(s); no ready issue found.",
                other_outcomes.len()
            ),
            json!({
                "ok": !all_failed,
                "subcommand": "tick",
                "parallel": true,
                "status": "triaged-batch",
                "mode": ctx.effective_mode,
                "limits": ctx.limits,
                "results": other_outcomes,
                "triaged": triaged_out,
                "deferred": [],
                "throttled": [],
                "quotaBackoffs": usize::from(preflight_outage),
            }),
            ctx.as_json,
        )));
    }

    if ready_items.len() == 1 && !preflight_outage {
        let one = ready_items.remove(0);
        let out = process_candidate(
            ctx,
            one,
            false,
            repo_files,
            repo_files_truncated,
            recent_commits,
        )?;
        if let Some(ts) = out.triage_summary {
            triaged_out.push(ts);
            return Ok(ParallelTickResult::NoReady(out.reply));
        }
        return Ok(ParallelTickResult::Reply(out.reply));
    }

    let mut queue: Vec<CandidateEntry> = ready_items;
    let mut active: BTreeMap<u64, WorkerScope> = BTreeMap::new();
    let mut completed_scopes: Vec<WorkerScope> = Vec::new();
    let mut pool_results: Vec<Value> = Vec::new();
    let mut deferred: Vec<Value> = Vec::new();
    let mut throttled: Vec<Value> = Vec::new();
    let mut all_pruned: Vec<String> = Vec::new();
    let mut quota_backoffs: usize = usize::from(preflight_outage);
    let mut quota_backoff_until_ms: i64 = if preflight_outage && ctx.limits.quota_backoff_ms > 0 {
        current_epoch_ms(ctx.input.now_override_ms) + ctx.limits.quota_backoff_ms as i64
    } else {
        0
    };

    std::thread::scope(|scope| {
        let (tx, rx) = mpsc::channel::<(u64, Result<CandidateOutcome, (i32, String, String)>)>();

        while !queue.is_empty() || !active.is_empty() {
            while !queue.is_empty() {
                let active_list: Vec<WorkerScope> = active.values().cloned().collect();
                let mut scope_list: Vec<WorkerScope> = active_list.clone();
                scope_list.extend(completed_scopes.iter().cloned());
                let active_paths: Vec<PathBuf> = active_list
                    .iter()
                    .filter_map(|w| w.worktree_path.as_deref().map(PathBuf::from))
                    .collect();

                let hr =
                    eval_tick_headroom(ctx, active.len(), &active_paths, quota_backoff_until_ms);
                for pr in &hr.pruned_worktrees {
                    if !all_pruned.contains(pr) {
                        all_pruned.push(pr.clone());
                    }
                }
                if !hr.can_spawn {
                    if active.is_empty() {
                        for rem in queue.drain(..) {
                            throttled.push(json!({
                                "issue": rem.issue_num,
                                "reasons": hr.reasons,
                            }));
                        }
                    }
                    break;
                }

                let next_idx = queue
                    .iter()
                    .position(|it| !has_file_conflict(&it.touched_files, &scope_list).conflict);
                let Some(idx) = next_idx else {
                    for rem in queue.drain(..) {
                        let c = has_file_conflict(&rem.touched_files, &scope_list);
                        deferred.push(json!({
                            "issue": rem.issue_num,
                            "reason": c.reason,
                            "conflictingIssue": c.conflicting_issue,
                            "matched": c.matched,
                        }));
                    }
                    break;
                };

                let item = queue.remove(idx);
                let iss_num = item.issue_num;
                let wt_pred = ctx
                    .wt_root
                    .join(format!("issue-{iss_num}"))
                    .to_string_lossy()
                    .into_owned();
                active.insert(
                    iss_num,
                    WorkerScope {
                        issue: Some(iss_num),
                        touched_files: item.touched_files.clone(),
                        worktree_path: Some(wt_pred),
                    },
                );
                let tx_i = tx.clone();
                scope.spawn(move || {
                    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        process_candidate(
                            ctx,
                            item,
                            true,
                            repo_files,
                            repo_files_truncated,
                            recent_commits,
                        )
                    }))
                    .unwrap_or_else(|_| {
                        Err((
                            1,
                            format!("worker thread panicked for issue #{iss_num}"),
                            "worker_panicked".to_string(),
                        ))
                    });
                    let _ = tx_i.send((iss_num, res));
                });
            }

            if active.is_empty() {
                break;
            }
            if let Ok((done_issue, done_res)) = rx.recv() {
                if let Some(sc) = active.remove(&done_issue) {
                    completed_scopes.push(sc);
                }
                match done_res {
                    Ok(out) => {
                        let val = reply_json_value(&out.reply, done_issue);
                        let is_parked = val.get("status").and_then(Value::as_str) == Some("parked");
                        if out.outage || is_parked {
                            quota_backoffs += 1;
                            if ctx.limits.quota_backoff_ms > 0 {
                                quota_backoff_until_ms =
                                    current_epoch_ms(ctx.input.now_override_ms)
                                        + ctx.limits.quota_backoff_ms as i64;
                            }
                        }
                        if let Some(ts) = out.triage_summary {
                            triaged_out.push(ts);
                        }
                        pool_results.push(val);
                    }
                    Err((_, msg, code)) => {
                        pool_results.push(json!({
                            "ok": false,
                            "issue": done_issue,
                            "error": code,
                            "message": msg,
                        }));
                    }
                }
            } else {
                break;
            }
        }
    });

    let mut outcomes = other_outcomes;
    outcomes.extend(pool_results);
    let any_ok = outcomes
        .iter()
        .any(|o| o.get("ok").and_then(Value::as_bool) != Some(false));
    let all_failed = !outcomes.is_empty() && !any_ok;
    let status = if !throttled.is_empty() && outcomes.is_empty() {
        "throttled"
    } else {
        "parallel-batch"
    };

    let mut m = Map::new();
    m.insert("event".to_string(), json!("tick-parallel"));
    m.insert("mode".to_string(), json!(ctx.effective_mode));
    m.insert("completed".to_string(), json!(outcomes.len()));
    m.insert("deferred".to_string(), json!(deferred.len()));
    m.insert("throttled".to_string(), json!(throttled.len()));
    m.insert("quotaBackoffs".to_string(), json!(quota_backoffs));
    m.insert("prunedWorktrees".to_string(), json!(all_pruned));
    log_tick_entry(ctx, m);

    let mut summary = format!(
        "Parallel tick complete: {} completed, {} deferred, {} throttled.",
        outcomes.len(),
        deferred.len(),
        throttled.len()
    );
    if !ctx.as_json {
        for outcome in &outcomes {
            if let Some(selection) = outcome["reviewerSelection"].as_str() {
                summary.push_str(&format!("\nIssue #{}: {selection}", outcome["issue"]));
            }
        }
    }
    Ok(ParallelTickResult::Reply(make_reply(
        if all_failed { 1 } else { 0 },
        &summary,
        json!({
            "ok": !all_failed,
            "subcommand": "tick",
            "parallel": true,
            "status": status,
            "mode": ctx.effective_mode,
            "limits": ctx.limits,
            "results": outcomes,
            "triaged": triaged_out,
            "deferred": deferred,
            "throttled": throttled,
            "quotaBackoffs": quota_backoffs,
            "prunedWorktrees": all_pruned,
        }),
        ctx.as_json,
    )))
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
    settings: Option<&Value>,
    bundled_workflow: bool,
    req_issue: Option<u64>,
    dry_run: bool,
    as_json: bool,
) -> Result<AutopilotCommandReply, (i32, String, String)> {
    let native_gh = NativeGhClient::new(input.env);
    let gh: &dyn GhClient = input.gh.unwrap_or(&native_gh);

    let mut limits = resolve_limits_for_repo(
        input.cwd,
        Some(&cfg.base),
        cfg,
        input.flags,
        None,
        false,
        input.env,
    )?;
    crate::machine_config::cap_limits(&mut limits, settings);
    let root = settings
        .and_then(|cfg| cfg["worktree_root"].as_str())
        .filter(|s| !s.is_empty());
    let wt_root = match root {
        Some(root) => default_worktree_root_for(Path::new(root), input.cwd),
        None => default_worktree_root_for(state_root, input.cwd),
    };
    let active_paths: Vec<_> = read_active_workers(state_root, &repo.full_name)
        .into_iter()
        .filter(|worker| !worker.worktree_path.is_empty())
        .map(|worker| PathBuf::from(worker.worktree_path))
        .collect();
    let startup_pruned =
        prune_stale_worktrees(input.cwd, &wt_root, &active_paths, input.env).pruned;
    let no_pr = crate::cli_helpers::no_pr(input);
    let ctx = TickCtx {
        input,
        gh,
        state_root,
        cfg,
        repo,
        builder_name,
        breaker,
        effective_mode,
        limits,
        wt_root,
        dry_run,
        no_pr,
        startup_pruned,
        as_json,
    };

    let preview = crate::triage::Preview {
        input,
        gh,
        state: state_root,
        repo,
        cfg,
        provider: builder_name,
        as_json,
        worktree_root: &ctx.wt_root,
        limits: &ctx.limits,
    };
    let go = input.subcommand == "go";
    if !dry_run && (go || (no_pr && cfg.local_build.enabled)) {
        let pending = crate::local_build::waiting_prompts(&preview, req_issue)
            .map_err(|err| (1, err, "prompt_handoff_read_failed".into()))?;
        if go || !pending.is_empty() {
            let capacity = if pending.is_empty() {
                0
            } else {
                let report = eval_tick_headroom(
                    &ctx,
                    read_active_workers(state_root, &repo.full_name).len(),
                    &[],
                    0,
                );
                if !report.can_spawn {
                    return Ok(make_reply(
                        0,
                        &report.summary,
                        json!({"ok":true,"subcommand":input.subcommand,"status":"throttled","capacity":report}),
                        as_json,
                    ));
                }
                if go {
                    pending.len()
                } else {
                    report.allowed_new as usize
                }
            };
            if let Some(reply) =
                crate::local_build::resume_waiting(&preview, &pending, capacity, go)
                    .map_err(|err| (1, err, "prompt_handoff_resume_failed".into()))?
            {
                return Ok(reply);
            }
        }
    }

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

    let pulls = if req_issue.is_none() || cfg.max_open_prs.is_some() {
        crate::triage::list_pages(gh, state_root, repo, "pulls", "state=open&", usize::MAX)
            .map_err(|err| (1, err, "pull_read_failed".into()))?
    } else {
        Vec::new()
    };
    let queue = if req_issue.is_none() {
        crate::triage::queue_reviews(gh, state_root, repo, cfg, &pulls)
            .map_err(|err| (1, err, "review_queue_failed".into()))?
    } else {
        crate::triage::read_review_queue(state_root, repo)
    };
    if cfg.max_open_prs.is_some_and(|cap| {
        pulls
            .iter()
            .filter(|pull| crate::triage::is_autopilot_pr(pull, repo))
            .count()
            >= cap
    }) {
        return Ok(make_reply(
            0,
            "Open Autopilot pull request limit reached.",
            json!({"ok":true, "subcommand":"tick", "status":"throttled", "reason":"max-open-prs","queue":queue}),
            as_json,
        ));
    }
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
        let opens = crate::triage::open_issues(gh, state_root, repo, usize::MAX)
            .map_err(|err| (1, err, "issue_read_failed".into()))?;
        let gql_pulls = gh
            .graphql(
                OPEN_PR_CLOSES_QUERY,
                &json!({ "owner": repo.owner, "repo": repo.repo }),
            )
            .ok();
        let cands = select_tick_candidates(
            &opens,
            Some(&pulls),
            gql_pulls.as_ref(),
            &repo.full_name,
            cfg,
            &recent_ledger,
        );
        (opens, cands)
    };

    let candidates: Vec<_> = candidates
        .into_iter()
        .filter(|issue| {
            cfg.buffer_minutes == 0
                || issue["created_at"]
                    .as_str()
                    .and_then(|date| chrono::DateTime::parse_from_rfc3339(date).ok())
                    .is_none_or(|created| {
                        current_epoch_ms(input.now_override_ms)
                            .saturating_sub(created.timestamp_millis())
                            >= cfg.buffer_minutes * 60_000
                    })
        })
        .collect();
    if dry_run || bundled_workflow || (no_pr && cfg.local_build.enabled) {
        if !candidates.is_empty() {
            let capacity = eval_tick_headroom(
                &ctx,
                read_active_workers(state_root, &repo.full_name).len(),
                &[],
                0,
            );
            if !capacity.can_spawn {
                return Ok(make_reply(
                    0,
                    &capacity.summary,
                    json!({"ok":true,"subcommand":"tick","status":"throttled","capacity":capacity,"queue":queue}),
                    as_json,
                ));
            }
        }
        let limit = if dry_run {
            candidates.len()
        } else {
            cfg.max_triage_per_tick as usize
        };
        return preview
            .run(
                &candidates[..candidates.len().min(limit)],
                req_issue.is_some(),
                &queue,
            )
            .map_err(|err| (1, err, "triage_failed".into()));
    }

    let open_nums: Vec<u64> = open_issues
        .iter()
        .filter_map(|v| v.get("number").and_then(Value::as_u64))
        .collect();
    let (repo_files, repo_files_truncated) = list_repo_files(input.cwd, input.env);
    let recent_commits = list_recent_commits(input.cwd, &cfg.base, input.env);

    let max_triage: usize = if req_issue.is_some() {
        1
    } else {
        cfg.max_triage_per_tick.max(1) as usize
    };
    let mut triaged: Vec<Value> = Vec::new();

    if req_issue.is_none() && !dry_run && ctx.limits.max_parallel > 1 {
        let mut eligible: Vec<CandidateEntry> = Vec::new();
        for cand in &candidates {
            if let EligibilityCheck::Eligible(entry) =
                check_candidate_eligibility(&ctx, cand, &bundles, &open_nums, req_issue)?
            {
                eligible.push(*entry);
                if eligible.len() >= max_triage {
                    break;
                }
            }
        }
        if eligible.len() >= 2 {
            match execute_parallel_tick(
                &ctx,
                eligible,
                &repo_files,
                repo_files_truncated,
                &recent_commits,
                &mut triaged,
            )? {
                ParallelTickResult::Reply(rep) => return Ok(rep),
                ParallelTickResult::NoReady(rep) => {
                    let shepherd_hr = || {
                        let active_now = read_active_workers(state_root, &repo.full_name);
                        eval_tick_headroom(&ctx, active_now.len(), &[], 0)
                    };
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
                        &shepherd_hr,
                    ) {
                        return pr_reply;
                    }
                    return Ok(rep);
                }
            }
        } else if eligible.len() == 1 {
            let one = eligible.remove(0);
            let out = process_candidate(
                &ctx,
                one,
                false,
                &repo_files,
                repo_files_truncated,
                &recent_commits,
            )?;
            if let Some(ts) = out.triage_summary {
                triaged.push(ts);
            } else if !out.claim_skipped {
                return Ok(out.reply);
            }
        }
    } else {
        let mut triaged_count: usize = 0;
        for cand in &candidates {
            if triaged_count >= max_triage {
                break;
            }
            let entry =
                match check_candidate_eligibility(&ctx, cand, &bundles, &open_nums, req_issue)? {
                    EligibilityCheck::Eligible(e) => *e,
                    EligibilityCheck::NotEligible => continue,
                    EligibilityCheck::ExplicitSkip(rep) => return Ok(rep),
                };
            triaged_count += 1;
            let out = process_candidate(
                &ctx,
                entry,
                false,
                &repo_files,
                repo_files_truncated,
                &recent_commits,
            )?;
            if out.claim_skipped {
                if req_issue.is_some() {
                    return Ok(out.reply);
                }
                continue;
            }
            if out.is_triage_item {
                if req_issue.is_some() {
                    return Ok(out.reply);
                }
                if let Some(ts) = out.triage_summary {
                    triaged.push(ts);
                }
                continue;
            }
            return Ok(out.reply);
        }
    }

    if req_issue.is_none() {
        let shepherd_hr = || {
            let active_now = read_active_workers(state_root, &repo.full_name);
            eval_tick_headroom(&ctx, active_now.len(), &[], 0)
        };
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
            &shepherd_hr,
        ) {
            return pr_reply;
        }
    }
    if !triaged.is_empty() {
        return Ok(make_reply(
            0,
            &format!("Triaged {} issue(s); no ready issue found.", triaged.len()),
            json!({
                "ok": true,
                "subcommand": "tick",
                "dryRun": dry_run,
                "mode": effective_mode,
                "status": "triaged-batch",
                "triaged": triaged,
            }),
            as_json,
        ));
    }
    if !dry_run {
        let mut m = Map::new();
        m.insert("event".to_string(), json!("tick"));
        m.insert("status".to_string(), json!("idle"));
        m.insert("mode".to_string(), json!(effective_mode));
        log_tick_entry(&ctx, m);
    }
    Ok(make_reply(
        0,
        &format!("Idle: no eligible unblocked issue for {}.", repo.full_name),
        json!({ "ok": true, "subcommand": "tick", "status": "idle", "mode": effective_mode }),
        as_json,
    ))
}
