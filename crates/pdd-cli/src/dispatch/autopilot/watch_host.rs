// Prompt: prompts/cli/autopilot-watch-host.prompt.md

//! Level-triggered 24/7 `pdd autopilot watch` reconciler host:
//! - Single-instance `watch.lock` via OS `flock`
//! - Full GitHub pagination (`Link: rel="next"`, `per_page=100`) + ETag `304` cache (full relist every 6h)
//! - Fail-closed CI checks (paginated check-runs + legacy commit statuses) and real PR mergeability
//! - Trusted base-ref policy + `PRD.md` gate + real PR diff protected-path & `undeclared_surface` checks
//! - Real `load_and_verify_receipt` (including Prompt Space ancestor & three-dot zero-code checks)
//! - Kernel-locked lease files, binding attempt/repair/triage caps, and hosted exit-4 backoff recovery
//! - Safe systemd/launchd `--install` / `--uninstall` preserving safety flags and operator env vars
//! - Per-tick profile reload, busy-host load throttling, binary-change self-exit, and 2-hour stall detector

use super::decision::{render_card, validate_decision, DecisionRecord, TRIAGE_SCHEMA_V2};
use super::gates::{
    default_remote_base, evaluate_policy_from_git, git_show_optional, load_and_verify_receipt,
    ship_check_with_surfaces, PolicyResult,
};
use super::profile::{Profile, ProfileMode, INVALID_PROFILE_MESSAGE, LOCAL_ONLY_ENV, PROFILE_ENV};
use super::watch::{
    compute_decision_key, plan_tick, settle_lease, DecisionKeyInput, HostState, LeaseRecord,
    TickPlan, WatchAction, WatchIssue, WatchPolicy, WatchPr, WatchSnapshot, LEASE_SCHEMA_V1,
    MAX_LEASE_ATTEMPTS,
};
use crate::dispatch::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use chrono::{DateTime, Duration as ChronoDuration, Utc};
use pdd_infra::git::{git_exec, git_root, resolve_commit};
use pdd_infra::github::{github_origin_repository, github_reply, GithubReply};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, TryLockError};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::OnceLock;
use std::thread;
use std::time::{Duration, Instant};

pub(super) const FULL_RELIST_HOURS: i64 = 6;
pub(super) const STALL_THRESHOLD_HOURS: i64 = 2;
pub(super) const DEFAULT_INTERVAL_SECS: u64 = 60;
pub(super) const DEFAULT_DEADLINE_SECS: u64 = 3600;
pub(super) const TRIAGE_TIMEOUT_SECS: u64 = 120;
pub(super) const DECISION_PROMPT_VERSION: &str = "triage-v2-prd-2";
pub(super) const MAX_TRIAGE_FAILURES: u32 = 2;

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub(super) struct TrustedCommentRecord {
    #[serde(default)]
    pub(super) login: String,
    #[serde(default)]
    pub(super) body: String,
    #[serde(default)]
    pub(super) created_at: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub(super) struct MergedPrRecord {
    #[serde(default)]
    pub(super) pr_number: u64,
    #[serde(default)]
    pub(super) branch: String,
    #[serde(default)]
    pub(super) merged_at: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub(super) struct GithubCache {
    #[serde(default)]
    pub(super) issues_etag: Option<String>,
    #[serde(default)]
    pub(super) last_full_relist: Option<String>,
    #[serde(default)]
    pub(super) raw_issues: Vec<Value>,
    #[serde(default)]
    pub(super) comments_by_issue: BTreeMap<u64, Vec<String>>,
    #[serde(default)]
    pub(super) comment_records_by_issue: BTreeMap<u64, Vec<TrustedCommentRecord>>,
    #[serde(default)]
    pub(super) comments_fetch_failed: BTreeSet<u64>,
    #[serde(default)]
    pub(super) merged_prs_by_issue: BTreeMap<u64, Vec<MergedPrRecord>>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub(super) struct HostBreakerRecord {
    #[serde(default)]
    pub(super) hosted_access_ineligible: bool,
    #[serde(default)]
    pub(super) breaker_card_posted: bool,
    #[serde(default)]
    pub(super) backoff_minutes: i64,
    #[serde(default)]
    pub(super) next_probe_at: Option<String>,
    #[serde(default)]
    pub(super) handled_leases: BTreeSet<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub(super) struct WatchProgressState {
    #[serde(default)]
    pub(super) last_progress_at: Option<String>,
    #[serde(default)]
    pub(super) last_fingerprint: Option<String>,
    #[serde(default)]
    pub(super) stalled: bool,
    #[serde(default)]
    pub(super) stall_card_posted: bool,
    #[serde(default)]
    pub(super) last_tick_at: Option<String>,
    #[serde(default)]
    pub(super) last_summary: Option<Value>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub(super) struct PrTrackState {
    #[serde(default)]
    pub(super) repair_rounds_sha: String,
    #[serde(default)]
    pub(super) repair_rounds: usize,
    #[serde(default)]
    pub(super) review_attempts_sha: String,
    #[serde(default)]
    pub(super) review_attempts: usize,
    #[serde(default)]
    pub(super) ship_card_posted_sha: Option<String>,
    #[serde(default)]
    pub(super) ship_blocked_sha: Option<String>,
    #[serde(default)]
    pub(super) review_parked_sha: Option<String>,
    #[serde(default)]
    pub(super) repair_parked_sha: Option<String>,
    #[serde(default)]
    pub(super) watcher_reviewed_sha: Option<String>,
    #[serde(default)]
    pub(super) watcher_review_verdict: Option<String>,
    #[serde(default)]
    pub(super) watcher_review_record: Option<Value>,
    #[serde(default)]
    pub(super) watcher_reviewed_proof_sha: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub(super) struct UnitAttemptState {
    #[serde(default)]
    pub(super) decision_key: String,
    #[serde(default)]
    pub(super) attempts: u32,
    #[serde(default)]
    pub(super) last_exit_code: Option<i64>,
    #[serde(default)]
    pub(super) park_card_posted: bool,
    #[serde(default)]
    pub(super) approval_card_posted: bool,
    #[serde(default)]
    pub(super) approved_content_sha: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub(super) struct TriageFailureState {
    #[serde(default)]
    pub(super) decision_key: String,
    #[serde(default)]
    pub(super) failures: u32,
    #[serde(default)]
    pub(super) park_card_posted: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(super) struct ShadowIssueReport {
    pub(super) issue: u64,
    pub(super) title: String,
    pub(super) state: String,
    pub(super) verdict: Option<String>,
    pub(super) kind: Option<String>,
    pub(super) adapted: bool,
    pub(super) target: Option<String>,
    pub(super) cites_count: usize,
    pub(super) reason: String,
}

#[derive(Debug, Clone)]
pub(super) struct WatchConfig {
    pub(super) once: bool,
    pub(super) shadow: bool,
    pub(super) shadow_prd: Option<PathBuf>,
    pub(super) install: bool,
    pub(super) uninstall: bool,
    pub(super) max_concurrent_override: Option<usize>,
    pub(super) draft_only_cli: bool,
    pub(super) interval_secs: u64,
    pub(super) as_json: bool,
}

pub(super) fn refuse(as_json: bool, code: &str, msg: &str, exit: i32) -> i32 {
    if as_json {
        let payload = json!({ "ok": false, "code": code, "message": msg });
        let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
    } else {
        write_stderr_safe(&format!("pdd autopilot watch: {msg}\n"));
    }
    exit
}

pub(super) fn sanitize_slug(repo: &str) -> String {
    let mut out = String::new();
    for ch in repo.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else if !out.ends_with('-') {
            out.push('-');
        }
    }
    out.trim_matches('-').to_string()
}

pub(super) fn atomic_write_json(path: &Path, value: &Value) -> std::io::Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let tmp = path.with_extension(format!("tmp.{}", std::process::id()));
    let mut f = File::create(&tmp)?;
    let bytes = serde_json::to_vec_pretty(value).unwrap_or_else(|_| b"{}".to_vec());
    f.write_all(&bytes)?;
    f.write_all(b"\n")?;
    f.sync_all()?;
    fs::rename(&tmp, path)?;
    Ok(())
}

pub(super) fn host_load_average() -> Option<f64> {
    #[cfg(target_os = "linux")]
    return fs::read_to_string("/proc/loadavg")
        .ok()?
        .split_whitespace()
        .next()?
        .parse()
        .ok();

    #[cfg(target_os = "macos")]
    {
        let out = Command::new("sysctl")
            .args(["-n", "vm.loadavg"])
            .output()
            .ok()?;
        if !out.status.success() {
            return None;
        }
        return String::from_utf8_lossy(&out.stdout)
            .split_ascii_whitespace()
            .find_map(|f| f.parse().ok());
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    None
}

pub(super) fn resolve_repo_name(root: &Path, opts: &RunCliOptions<'_>) -> Result<String, String> {
    if let Some(override_repo) = opts
        .env
        .get("PDD_AUTOPILOT_REPO")
        .map(String::as_str)
        .filter(|s| !s.trim().is_empty())
    {
        return Ok(override_repo.trim().to_string());
    }
    let out = git_exec(root, &["remote", "get-url", "origin"]);
    if !out.ok() {
        return Err("Cannot read git origin remote URL.".to_string());
    }
    let url = out.stdout_utf8().trim().to_string();
    if let Some(repo) = github_origin_repository(&url) {
        return Ok(repo);
    }
    let stem = Path::new(&url)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("local-repo");
    Ok(format!("local/{stem}"))
}

#[path = "watch_github.rs"]
mod github;
#[path = "watch_supervisor.rs"]
mod supervisor;
#[path = "watch_workers.rs"]
mod workers;
use github::*;
use supervisor::*;
use workers::*;

fn run_single_tick(
    opts: &RunCliOptions<'_>,
    root: &Path,
    repo: &str,
    profile: &Profile,
    state_dir: &Path,
    cfg: &WatchConfig,
) -> Result<Value, String> {
    let github_writes = AtomicUsize::new(0);
    let base_ref = default_remote_base(root).unwrap_or_else(|| "origin/main".to_string());
    let base_branch = base_ref
        .strip_prefix("refs/remotes/origin/")
        .or_else(|| base_ref.strip_prefix("origin/"))
        .unwrap_or("main");
    let _ = git_exec(root, &["fetch", "origin", base_branch, "--quiet"]);

    let (mut policy, base_sha_opt, _) = evaluate_policy_from_git(root, &base_ref, &base_ref);
    let base_sha = base_sha_opt
        .or_else(|| resolve_commit(root, &base_ref))
        .ok_or_else(|| format!("Cannot resolve base ref {base_ref}."))?;

    let prd_md = if cfg.shadow {
        if let Some(shadow_prd) = &cfg.shadow_prd {
            Some(fs::read_to_string(shadow_prd).map_err(|e| {
                format!("Failed reading --shadow-prd {}: {e}", shadow_prd.display())
            })?)
        } else {
            git_show_optional(root, &base_sha, "PRD.md")?
        }
    } else {
        git_show_optional(root, &base_sha, "PRD.md")?
    };
    let triage_md = git_show_optional(root, &base_sha, ".pdd/autopilot/triage.md")?;
    if cfg.shadow && cfg.shadow_prd.is_some() {
        let workflow_md = git_show_optional(root, &base_sha, "WORKFLOW.md")?;
        let product_plan_md = git_show_optional(root, &base_sha, "product/plan.md")?;
        policy = super::gates::check_policy(&super::gates::PolicyInput {
            base_ref: &base_ref,
            diff_ref: &base_ref,
            workflow_md: workflow_md.as_deref(),
            triage_md: triage_md.as_deref(),
            prd_md: prd_md.as_deref(),
            diff_prd_md: prd_md.as_deref(),
            product_plan_md: product_plan_md.as_deref(),
            diff_product_plan_md: product_plan_md.as_deref(),
            changed_files: &[],
        });
    }

    let prd_blob_sha = blob_sha_hex(prd_md.as_deref());
    let triage_blob_sha = blob_sha_hex(triage_md.as_deref());
    let is_public_repo = detect_public_repo(opts, repo, state_dir);

    // Check host breaker recovery probe and settle any daemon-mode worker exit-4 records
    let leases_dir = state_dir.join("leases");
    let decisions_dir = state_dir.join("decisions");
    fs::create_dir_all(&decisions_dir).map_err(|e| e.to_string())?;

    let mut breaker = load_host_breaker(&profile.state_root);
    maybe_probe_host_breaker(opts, &profile.state_root, &mut breaker);

    let mut leases = load_leases(&leases_dir);
    let mut preflight_paused_units = BTreeSet::new();
    for lease in &leases {
        if !lease.locked && lease.has_exit_record {
            if let Ok(raw) = fs::read_to_string(&lease.exit_record) {
                if let Ok(val) = serde_json::from_str::<Value>(&raw) {
                    if val
                        .get("preflight_blocked")
                        .and_then(Value::as_bool)
                        .unwrap_or(false)
                    {
                        // Transient host preflight refusal (e.g. brief disk shortage): pause, refund PR counters, do NOT count as crash/park!
                        if let Some(pr_num) = lease
                            .unit
                            .strip_prefix("pr-")
                            .and_then(|s| s.parse::<u64>().ok())
                        {
                            let mut track = load_pr_track(state_dir, pr_num);
                            if lease.phase == "repair" {
                                track.repair_rounds = track.repair_rounds.saturating_sub(1);
                            } else if lease.phase == "review" {
                                track.review_attempts = track.review_attempts.saturating_sub(1);
                            }
                            save_pr_track(state_dir, pr_num, &track);
                        }
                        let unit_safe = sanitize_slug(&lease.unit);
                        let _ = fs::remove_file(leases_dir.join(format!("{unit_safe}.lease.json")));
                        let _ = fs::remove_file(leases_dir.join(format!("{unit_safe}.lease.lock")));
                        let _ = fs::remove_file(&lease.exit_record);
                        preflight_paused_units.insert(lease.unit.clone());
                        continue;
                    }
                    if let Some(ec) = val.get("exit_code").and_then(Value::as_i64) {
                        let lease_sig = format!("{}:{}", lease.unit, lease.started_at);
                        if ec == 4 && !breaker.handled_leases.contains(&lease_sig) {
                            breaker.handled_leases.insert(lease_sig);
                            trip_host_breaker(&profile.state_root, &mut breaker);
                        }
                        // Record BOTH non-zero AND exit-0 attempts for build/resume so exit-0 without PR parks at attempt 3!
                        if matches!(lease.phase.as_str(), "build" | "resume")
                            && !lease.decision_key.is_empty()
                        {
                            let mut att =
                                load_unit_attempts(state_dir, &lease.unit, &lease.decision_key);
                            if att.attempts < lease.attempt {
                                att.attempts = lease.attempt;
                                att.last_exit_code = Some(ec);
                                save_unit_attempts(state_dir, &lease.unit, &att);
                            }
                        }
                    }
                }
            }
        }
    }
    if !preflight_paused_units.is_empty() {
        leases.retain(|l| l.locked || !preflight_paused_units.contains(&l.unit));
    }

    let cache_path = state_dir.join("github-cache.json");
    let (raw_issues, etag_hit) = fetch_paginated_issues(opts, repo, &cache_path)?;
    let raw_prs = fetch_paginated_pulls(opts, repo)?;
    let recent_merged_prs = fetch_recent_merged_prs(opts, repo)?;
    let mut gh_cache_for_comments: GithubCache = fs::read_to_string(&cache_path)
        .ok()
        .and_then(|s| serde_json::from_str(&s).ok())
        .unwrap_or_default();
    let mut comments_dirty = false;

    for mpr in &recent_merged_prs {
        let m_num = mpr.get("number").and_then(Value::as_u64).unwrap_or(0);
        let merged_at = mpr
            .get("merged_at")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let m_branch = mpr
            .get("head")
            .and_then(|h| h.get("ref"))
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let (_, all_linked) = extract_linked_issues_from_pr(mpr);
        for iss in all_linked {
            let list = gh_cache_for_comments
                .merged_prs_by_issue
                .entry(iss)
                .or_default();
            if !list.iter().any(|r| r.pr_number == m_num) {
                list.push(MergedPrRecord {
                    pr_number: m_num,
                    branch: m_branch.clone(),
                    merged_at: merged_at.clone(),
                });
                comments_dirty = true;
            }
        }
    }
    let merged_prs_by_issue = gh_cache_for_comments.merged_prs_by_issue.clone();
    let active_pr_leases: BTreeSet<u64> = leases
        .iter()
        .filter(|l| l.locked)
        .filter_map(|l| {
            l.unit
                .strip_prefix("pr-")
                .and_then(|s| s.parse::<u64>().ok())
        })
        .collect();

    let mut issue_has_open_pr = BTreeSet::new();
    let mut watch_prs = Vec::new();
    for pr in &raw_prs {
        // P1 #11: Reject outside fork PRs so untrusted forks never trigger paid workers or hijack issues!
        let is_fork = pr
            .get("head")
            .and_then(|h| h.get("repo"))
            .and_then(|r| r.get("full_name"))
            .and_then(Value::as_str)
            .is_some_and(|full| !full.eq_ignore_ascii_case(repo));
        if is_fork {
            continue;
        }
        let (linked_issue, all_linked) = extract_linked_issues_from_pr(pr);
        for &iss in &all_linked {
            issue_has_open_pr.insert(iss);
        }
        let branch = pr
            .get("head")
            .and_then(|h| h.get("ref"))
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        if !branch.starts_with("pdd/issue-") {
            continue;
        }
        let pr_num = pr.get("number").and_then(Value::as_u64).unwrap_or(0);
        let head_sha = pr
            .get("head")
            .and_then(|h| h.get("sha"))
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let draft = pr.get("draft").and_then(Value::as_bool).unwrap_or(false);
        let list_mergeable = pr.get("mergeable").and_then(Value::as_bool);
        let mergeable = fetch_pr_mergeable(opts, repo, pr_num, list_mergeable);
        let ci_state = fetch_pr_ci_state(opts, repo, &head_sha);

        // Ingest any completed read-only review worker verdict log for this PR head
        ingest_review_worker_log(
            state_dir,
            pr_num,
            linked_issue,
            &head_sha,
            &profile.reviewer_cli,
        );

        let _ = git_exec(root, &["fetch", "origin", &branch, "--quiet"]);
        let remote_branch = format!("origin/{branch}");
        let pr_diff_ref = if resolve_commit(root, &head_sha).is_some() {
            head_sha.as_str()
        } else if resolve_commit(root, &remote_branch).is_some() {
            remote_branch.as_str()
        } else {
            ""
        };
        let protected_modified = if !pr_diff_ref.is_empty() {
            let (pr_pol, _, _) = evaluate_policy_from_git(root, &base_ref, pr_diff_ref);
            !pr_pol.ok
        } else {
            true
        };

        let mut track = load_pr_track(state_dir, pr_num);
        // P1-A: NEVER reset repair_rounds on watcher-driven repair pushes! Only reset if the PR
        // was ALREADY parked (watcher stopped touching it) and an external human push advanced head_sha.
        if track
            .repair_parked_sha
            .as_deref()
            .is_some_and(|parked| !parked.eq_ignore_ascii_case(&head_sha))
        {
            track.repair_rounds = 0;
            track.repair_parked_sha = None;
            save_pr_track(state_dir, pr_num, &track);
        }
        // P1-B: If a previous review returned non-SHIP (e.g. REQUEST_CHANGES due to missing proof)
        // and a proof-only repair updated the same-SHA builder receipt proof, invalidate the stale
        // review so a fresh cross-family review runs immediately!
        if track
            .watcher_reviewed_sha
            .as_deref()
            .is_some_and(|s| s.eq_ignore_ascii_case(&head_sha))
            && !track
                .watcher_review_verdict
                .as_deref()
                .is_some_and(|v| v.eq_ignore_ascii_case("SHIP"))
        {
            let cur_proof_sha = compute_builder_proof_sha(
                &state_dir.join("receipts"),
                pr_num,
                linked_issue,
                &head_sha,
            );
            let prev_proof_sha = track.watcher_reviewed_proof_sha.as_deref().unwrap_or("");
            if !cur_proof_sha.is_empty() && cur_proof_sha != prev_proof_sha {
                track.watcher_reviewed_sha = None;
                track.watcher_review_verdict = None;
                track.watcher_review_record = None;
                track.watcher_reviewed_proof_sha = None;
                track.review_attempts = 0;
                save_pr_track(state_dir, pr_num, &track);
            }
        }
        // Require watcher-executed review for this exact head_sha AND combine builder proof
        // with watcher-owned review record so proof-only repairs succeed and workers cannot self-sign!
        let watcher_verified = track
            .watcher_reviewed_sha
            .as_deref()
            .is_some_and(|s| s.eq_ignore_ascii_case(&head_sha));
        let mut reviewed_sha = None;
        let mut receipt_valid = false;
        if watcher_verified {
            reviewed_sha = Some(head_sha.clone());
            if let Some((res, _)) = verify_pr_receipt_with_watcher_review(
                root,
                state_dir,
                pr_num,
                linked_issue,
                &head_sha,
                &track,
            ) {
                receipt_valid = res.ok;
            }
        }
        let reviewed_current = watcher_verified;

        if ci_state == "green" && mergeable && receipt_valid && track.repair_rounds > 0 {
            track.repair_rounds = 0;
            save_pr_track(state_dir, pr_num, &track);
        }
        let pr_lease_active = active_pr_leases.contains(&pr_num);
        // Only apply review cap when head is STILL unreviewed AND no review worker is currently active!
        let review_cap_hit = !reviewed_current
            && !pr_lease_active
            && track.review_attempts_sha.eq_ignore_ascii_case(&head_sha)
            && track.review_attempts >= policy.max_repair_rounds.saturating_add(1);
        if review_cap_hit
            && !track
                .review_parked_sha
                .as_deref()
                .is_some_and(|s| s.eq_ignore_ascii_case(&head_sha))
        {
            append_inbox_card(
                state_dir,
                &format!(
                    "[PARKED] PR #{pr_num} ({head_sha}) reached review attempt cap without a valid review record."
                ),
            );
            track.review_parked_sha = Some(head_sha.clone());
            save_pr_track(state_dir, pr_num, &track);
        }
        let repair_cap_hit = !pr_lease_active
            && track.repair_rounds >= policy.max_repair_rounds
            && (ci_state == "red" || !mergeable || (reviewed_current && !receipt_valid));
        if repair_cap_hit
            && !track
                .repair_parked_sha
                .as_deref()
                .is_some_and(|s| s.eq_ignore_ascii_case(&head_sha))
        {
            append_inbox_card(
                state_dir,
                &format!(
                    "[PARKED] PR #{pr_num} ({head_sha}) exhausted {} repair rounds; manual intervention needed.",
                    policy.max_repair_rounds
                ),
            );
            track.repair_parked_sha = Some(head_sha.clone());
            save_pr_track(state_dir, pr_num, &track);
        }
        let already_handed_off = track
            .ship_card_posted_sha
            .as_deref()
            .is_some_and(|sha| sha.eq_ignore_ascii_case(&head_sha));
        let ship_blocked = track
            .ship_blocked_sha
            .as_deref()
            .is_some_and(|sha| sha.eq_ignore_ascii_case(&head_sha));
        if !(already_handed_off && ci_state == "green" && mergeable && receipt_valid)
            && !ship_blocked
            && !review_cap_hit
        {
            watch_prs.push(WatchPr {
                number: pr_num,
                issue: linked_issue,
                branch,
                head_sha,
                draft,
                ci_state,
                mergeable,
                reviewed_sha,
                repair_rounds: track.repair_rounds,
                protected_modified,
                receipt_valid,
            });
        }
    }

    let open_issue_numbers: BTreeSet<u64> = raw_issues
        .iter()
        .filter_map(|v| v.get("number").and_then(Value::as_u64))
        .collect();
    let existing_decisions = load_valid_decisions(
        &decisions_dir,
        prd_md.as_deref(),
        triage_md.as_deref(),
        &profile.repo_aliases,
        is_public_repo,
    );

    let mut raw_issue_map: BTreeMap<u64, &Value> = BTreeMap::new();
    let mut trusted_comments_by_issue: BTreeMap<u64, Vec<String>> = BTreeMap::new();
    let mut merged_summary_by_issue: BTreeMap<u64, Vec<String>> = BTreeMap::new();
    let mut build_authorized_by_issue: BTreeMap<u64, bool> = BTreeMap::new();
    let mut watch_issues = Vec::with_capacity(raw_issues.len());
    for item in &raw_issues {
        let num = item.get("number").and_then(Value::as_u64).unwrap_or(0);
        if num == 0 {
            continue;
        }
        raw_issue_map.insert(num, item);
        let title = item.get("title").and_then(Value::as_str).unwrap_or("");
        let body = item.get("body").and_then(Value::as_str).unwrap_or("");
        let state = item.get("state").and_then(Value::as_str).unwrap_or("open");
        let labels: Vec<String> = item
            .get("labels")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(|l| l.get("name").and_then(Value::as_str).map(String::from))
            .collect();
        let assignee = item
            .get("assignee")
            .and_then(|a| a.get("login"))
            .and_then(Value::as_str)
            .map(String::from);
        let comment_count = item.get("comments").and_then(Value::as_u64).unwrap_or(0);
        // On HTTP 304, reuse cached comments UNLESS the previous comment fetch failed!
        let prev_comment_failed = gh_cache_for_comments.comments_fetch_failed.contains(&num);
        let comment_records = if comment_count == 0 {
            if prev_comment_failed {
                gh_cache_for_comments.comments_fetch_failed.remove(&num);
                comments_dirty = true;
            }
            Vec::new()
        } else if etag_hit && !prev_comment_failed {
            gh_cache_for_comments
                .comment_records_by_issue
                .get(&num)
                .cloned()
                .unwrap_or_default()
        } else {
            match fetch_trusted_issue_comments(opts, repo, num, &policy) {
                Ok(recs) => {
                    let flat: Vec<String> = recs
                        .iter()
                        .map(|r| format!("{}: {}", r.login, r.body))
                        .collect();
                    gh_cache_for_comments.comments_by_issue.insert(num, flat);
                    gh_cache_for_comments
                        .comment_records_by_issue
                        .insert(num, recs.clone());
                    gh_cache_for_comments.comments_fetch_failed.remove(&num);
                    comments_dirty = true;
                    recs
                }
                Err(_) => {
                    gh_cache_for_comments.comments_fetch_failed.insert(num);
                    comments_dirty = true;
                    gh_cache_for_comments
                        .comment_records_by_issue
                        .get(&num)
                        .cloned()
                        .unwrap_or_default()
                }
            }
        };
        let trusted_comments: Vec<String> = comment_records
            .iter()
            .map(|r| format!("{}: {}", r.login, r.body))
            .collect();
        trusted_comments_by_issue.insert(num, trusted_comments.clone());

        // Compute dependency_states from cached wait_on AND persisted merged linked PRs so merges trigger re-decision!
        let mut dependency_states = BTreeMap::new();
        let author_assoc_norm = normalize_author_association(
            item.get("author_association")
                .and_then(Value::as_str)
                .unwrap_or("NONE"),
        );
        dependency_states.insert(
            "author_association".to_string(),
            author_assoc_norm.to_string(),
        );
        if let Some(prev_dec) = existing_decisions.iter().find(|d| d.issue == num) {
            for dep in &prev_dec.wait_on {
                if let Ok(dep_num) = dep.trim().trim_start_matches('#').parse::<u64>() {
                    let st = if open_issue_numbers.contains(&dep_num) {
                        "open"
                    } else {
                        "closed"
                    };
                    dependency_states.insert(format!("#{dep_num}"), st.to_string());
                }
            }
        }
        let mut merged_lines = Vec::new();
        if let Some(mprs) = merged_prs_by_issue.get(&num) {
            for mpr in mprs {
                dependency_states.insert(
                    format!("merged_pr:#{}", mpr.pr_number),
                    mpr.merged_at.clone(),
                );
                merged_lines.push(format!(
                    "PR #{} (branch {}) merged at {}",
                    mpr.pr_number, mpr.branch, mpr.merged_at
                ));
            }
        }
        merged_summary_by_issue.insert(num, merged_lines);

        let key_out = compute_decision_key(&DecisionKeyInput {
            title: title.to_string(),
            body: body.to_string(),
            state: state.to_string(),
            labels,
            trusted_comments,
            dependency_states,
            prd_blob_sha: prd_blob_sha.clone(),
            triage_blob_sha: triage_blob_sha.clone(),
            prompt_version: DECISION_PROMPT_VERSION.to_string(),
            base_short_sha: None,
            updated_at: None,
            autopilot_comments: Vec::new(),
        });

        // P1-3: Retire stale non-locked leases if issue decision_key changed (unparks after edit/comment/PRD update!)
        let mut stale_units = Vec::new();
        for l in &leases {
            if !l.locked
                && l.issues.contains(&num)
                && !l.decision_key.is_empty()
                && l.decision_key != key_out.decision_key
            {
                stale_units.push(l.unit.clone());
                let unit_safe = sanitize_slug(&l.unit);
                let _ = fs::remove_file(leases_dir.join(format!("{unit_safe}.lease.json")));
                let _ = fs::remove_file(leases_dir.join(format!("{unit_safe}.lease.lock")));
            }
        }
        if !stale_units.is_empty() {
            leases.retain(|l| l.locked || !stale_units.contains(&l.unit));
        }

        // Also detect 3 real SIGKILL crashes (no exit record, attempt >= MAX_LEASE_ATTEMPTS) and post ONE [PARKED] card!
        let crashed_parked_lease = leases.iter().any(|l| {
            !l.locked
                && !l.has_exit_record
                && l.issues.contains(&num)
                && l.attempt >= MAX_LEASE_ATTEMPTS
                && (l.decision_key.is_empty() || l.decision_key == key_out.decision_key)
        });

        // Synthesize a parked lease when persisted unit failures OR triage failures OR 3 real crashes exhausted retries!
        let att = load_unit_attempts(state_dir, &num.to_string(), &key_out.decision_key);
        let tf = load_triage_failures(state_dir, num, &key_out.decision_key);
        if !issue_has_open_pr.contains(&num)
            && (att.attempts >= MAX_LEASE_ATTEMPTS
                || crashed_parked_lease
                || tf.failures >= MAX_TRIAGE_FAILURES)
            && !leases.iter().any(|l| l.issues.contains(&num) && l.locked)
        {
            if crashed_parked_lease && !att.park_card_posted && att.attempts < MAX_LEASE_ATTEMPTS {
                append_inbox_card(
                    state_dir,
                    &format!("[PARKED] Issue #{num} crashed {MAX_LEASE_ATTEMPTS} times without exit record; manual inspection needed."),
                );
                let mut updated = att.clone();
                updated.attempts = MAX_LEASE_ATTEMPTS;
                updated.park_card_posted = true;
                save_unit_attempts(state_dir, &num.to_string(), &updated);
            }
            if att.attempts >= MAX_LEASE_ATTEMPTS && !att.park_card_posted {
                append_inbox_card(
                    state_dir,
                    &format!("[PARKED] Issue #{num} reached {MAX_LEASE_ATTEMPTS} failed build attempts; manual inspection needed."),
                );
                let mut updated = att;
                updated.park_card_posted = true;
                save_unit_attempts(state_dir, &num.to_string(), &updated);
            }
            if tf.failures >= MAX_TRIAGE_FAILURES && !tf.park_card_posted {
                append_inbox_card(
                    state_dir,
                    &format!("[PARKED] Issue #{num} failed PRD triage validation {MAX_TRIAGE_FAILURES} times; manual triage needed."),
                );
                let mut updated = tf;
                updated.park_card_posted = true;
                save_triage_failures(state_dir, num, &updated);
            }
            leases.retain(|l| !l.issues.contains(&num));
            leases.push(LeaseRecord {
                schema: LEASE_SCHEMA_V1.to_string(),
                unit: num.to_string(),
                issues: vec![num],
                phase: "parked".to_string(),
                attempt: MAX_LEASE_ATTEMPTS,
                decision_key: key_out.decision_key.clone(),
                branch: format!("pdd/issue-{num}"),
                worktree: String::new(),
                started_at: Utc::now().to_rfc3339(),
                deadline: Utc::now().to_rfc3339(),
                exit_record: String::new(),
                locked: false,
                has_exit_record: false,
            });
        }

        // P1-6: Strict content-bound maintainer approval for external-author public issues!
        let issue_updated_at = item.get("updated_at").and_then(Value::as_str).unwrap_or("");
        let content_sha = blob_sha_hex(Some(&format!("{title}\n---\n{body}")));
        let mut att_auth = load_unit_attempts(state_dir, &num.to_string(), &key_out.decision_key);
        let saved_approved_sha = load_approved_content_sha(state_dir, num);
        let author_trusted = if !is_public_repo
            || is_trusted_actor(item, &policy)
            || saved_approved_sha.as_deref() == Some(content_sha.as_str())
        {
            true
        } else if comment_approves_issue_content(&comment_records, issue_updated_at) {
            save_approved_content_sha(state_dir, num, &content_sha);
            true
        } else {
            // If issue already triaged `ready`, emit ONE [APPROVAL] inbox card (never spending a planner slot!)
            let is_ready_dec = existing_decisions.iter().any(|d| {
                d.issue == num && d.decision_key == key_out.decision_key && d.verdict == "ready"
            });
            if is_ready_dec && !att_auth.approval_card_posted && !cfg.shadow {
                append_inbox_card(
                    state_dir,
                    &format!(
                        "[APPROVAL] Issue #{num} was authored by an external account on public repo `{repo}`; reply with `autopilot: approve` from a maintainer account to authorize write-access build."
                    ),
                );
                att_auth.approval_card_posted = true;
                save_unit_attempts(state_dir, &num.to_string(), &att_auth);
            }
            false
        };
        build_authorized_by_issue.insert(num, author_trusted);

        watch_issues.push(WatchIssue {
            number: num,
            decision_key: key_out.decision_key,
            has_open_pr: issue_has_open_pr.contains(&num),
            build_authorized: author_trusted,
            assignee,
            wait_on: Vec::new(),
            card_posted: false,
            routed_posted: false,
            settled_posted: false,
        });
    }

    let local_only = opts.env.get(LOCAL_ONLY_ENV).is_some_and(|v| v == "1");
    let effective_mode = if !local_only
        && !cfg.draft_only_cli
        && !profile.draft_pr_only
        && !policy.draft_pr_only
        && policy.mode == "auto"
        && profile.mode == ProfileMode::Auto
    {
        "auto".to_string()
    } else {
        "observe".to_string()
    };
    let effective_draft_only = cfg.draft_only_cli
        || profile.draft_pr_only
        || policy.draft_pr_only
        || effective_mode != "auto";
    let slots = effective_concurrency(&policy, cfg.max_concurrent_override);

    let watch_policy = WatchPolicy {
        ok: policy.ok,
        mode: effective_mode.clone(),
        code_space: policy.code_space.clone(),
        max_concurrent: slots,
        draft_pr_only: effective_draft_only,
        max_repair_rounds: policy.max_repair_rounds,
        max_turns: policy.max_turns,
        max_cost_usd: policy.max_cost_usd,
        timeout_minutes: policy.timeout_minutes,
    };

    let snapshot = WatchSnapshot {
        base_ref: base_ref.clone(),
        prd_blob_sha,
        triage_blob_sha,
        issues: watch_issues,
        pull_requests: watch_prs,
    };

    if comments_dirty {
        let _ = atomic_write_json(
            &cache_path,
            &serde_json::to_value(&gh_cache_for_comments).unwrap_or(json!({})),
        );
    }
    let mut decisions = existing_decisions;
    let mut host_state = HostState {
        hosted_access_ineligible: breaker.hosted_access_ineligible,
        breaker_card_posted: breaker.breaker_card_posted,
    };

    // P1 #10: In --shadow mode, never let skipped build/PR actions starve decide slots!
    let plan = if cfg.shadow {
        let shadow_snap = WatchSnapshot {
            pull_requests: Vec::new(),
            ..snapshot.clone()
        };
        let shadow_decisions: Vec<DecisionRecord> = decisions
            .iter()
            .map(|d| {
                let mut copy = d.clone();
                if copy.verdict == "ready" {
                    copy.verdict = "waiting".to_string();
                }
                copy
            })
            .collect();
        plan_tick(
            &shadow_snap,
            &leases,
            &shadow_decisions,
            &watch_policy,
            slots,
            &host_state,
        )
    } else {
        plan_tick(
            &snapshot,
            &leases,
            &decisions,
            &watch_policy,
            slots,
            &host_state,
        )
    };
    if let Some(card) = &plan.breaker_card {
        append_inbox_card(state_dir, card);
        breaker.breaker_card_posted = true;
        host_state.breaker_card_posted = true;
        save_host_breaker(&profile.state_root, &breaker);
    }

    let mut dispatched = Vec::new();
    let mut spawned_handles: Vec<(String, String, String, u32, PathBuf, PathBuf)> = Vec::new();
    let mut triage_errors = Vec::new();

    for action in &plan.actions {
        if action.kind == "decide" {
            let Some(iss_num) = action.issue else {
                continue;
            };
            let Some(&issue_raw) = raw_issue_map.get(&iss_num) else {
                continue;
            };
            let dk = snapshot
                .issues
                .iter()
                .find(|i| i.number == iss_num)
                .map(|i| i.decision_key.as_str())
                .unwrap_or("");

            let issue_comments = trusted_comments_by_issue
                .get(&iss_num)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let issue_merged = merged_summary_by_issue
                .get(&iss_num)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let res = run_readonly_triage_agent(
                opts,
                root,
                issue_raw,
                issue_comments,
                issue_merged,
                dk,
                prd_md.as_deref(),
                triage_md.as_deref(),
                false,
                &profile.reviewer_cli,
            );
            match res {
                Ok(dec) => {
                    let check = validate_decision(
                        &dec,
                        prd_md.as_deref(),
                        triage_md.as_deref(),
                        &profile.repo_aliases,
                        is_public_repo,
                    );
                    let final_dec = if check.ok {
                        Some(dec)
                    } else if check.retry_other_family {
                        match run_readonly_triage_agent(
                            opts,
                            root,
                            issue_raw,
                            issue_comments,
                            issue_merged,
                            dk,
                            prd_md.as_deref(),
                            triage_md.as_deref(),
                            true,
                            &profile.reviewer_cli,
                        ) {
                            Ok(retry_dec)
                                if validate_decision(
                                    &retry_dec,
                                    prd_md.as_deref(),
                                    triage_md.as_deref(),
                                    &profile.repo_aliases,
                                    is_public_repo,
                                )
                                .ok =>
                            {
                                Some(retry_dec)
                            }
                            Ok(_) => {
                                triage_errors.push(format!(
                                    "Issue #{iss_num}: retry decision still failed PRD validation"
                                ));
                                None
                            }
                            Err(e) => {
                                triage_errors.push(format!("Issue #{iss_num} retry error: {e}"));
                                None
                            }
                        }
                    } else {
                        triage_errors.push(format!(
                            "Issue #{iss_num}: invalid decision {:?}",
                            check.violations
                        ));
                        None
                    };

                    if let Some(valid_dec) = final_dec {
                        let out_path = decisions_dir.join(format!("{iss_num}.json"));
                        let _ = atomic_write_json(
                            &out_path,
                            &serde_json::to_value(&valid_dec).unwrap_or(json!({})),
                        );
                        if valid_dec.verdict == "needs-person" {
                            let card =
                                render_card(&valid_dec, &profile.repo_aliases, is_public_repo);
                            if let Some(text) = card.card {
                                append_inbox_card(state_dir, &text);
                            }
                        }
                        decisions.retain(|d| d.issue != valid_dec.issue);
                        decisions.push(valid_dec);
                        dispatched.push(action.clone());
                    } else {
                        // Record validation failure so bad issues park after MAX_TRIAGE_FAILURES instead of starving queue
                        let mut tf = load_triage_failures(state_dir, iss_num, dk);
                        tf.failures += 1;
                        save_triage_failures(state_dir, iss_num, &tf);
                    }
                }
                Err(err) if err == "access_ineligible" => {
                    trip_host_breaker(&profile.state_root, &mut breaker);
                    host_state.hosted_access_ineligible = true;
                    triage_errors.push(format!("Issue #{iss_num}: hosted access_ineligible"));
                    break;
                }
                Err(err) => {
                    let mut tf = load_triage_failures(state_dir, iss_num, dk);
                    tf.failures += 1;
                    save_triage_failures(state_dir, iss_num, &tf);
                    triage_errors.push(format!("Issue #{iss_num}: {err}"));
                }
            }
            continue;
        }

        if cfg.shadow {
            continue;
        }

        if action.kind == "ship" {
            let Some(pr_num) = action.pr else {
                continue;
            };
            let Some(pr) = snapshot.pull_requests.iter().find(|p| p.number == pr_num) else {
                continue;
            };
            // REAL ship gates: fetch PR branch/head, evaluate policy on real base...pr_head diff,
            // run real load_and_verify_receipt (ancestor + three-dot zero-code), check declared vs observed surface_delta!
            let _ = git_exec(root, &["fetch", "origin", &pr.branch, "--quiet"]);
            let diff_target = if resolve_commit(root, &pr.head_sha).is_some() {
                pr.head_sha.clone()
            } else {
                format!("origin/{}", pr.branch)
            };
            let (pr_policy, pr_base_sha, pr_diff_sha) =
                evaluate_policy_from_git(root, &base_ref, &diff_target);
            let ship_track = load_pr_track(state_dir, pr_num);
            let Some((mut real_receipt, merged_val)) = verify_pr_receipt_with_watcher_review(
                root,
                state_dir,
                pr_num,
                pr.issue,
                &pr.head_sha,
                &ship_track,
            ) else {
                triage_errors.push(format!("PR #{pr_num}: missing receipt file for ship-check"));
                continue;
            };
            let receipt_raw_json: Option<Value> = Some(merged_val);
            let linked_dec = pr
                .issue
                .and_then(|i| decisions.iter().find(|d| d.issue == i));
            let is_unchanged_bug = linked_dec
                .is_some_and(|d| d.kind.as_deref() == Some("bug") && d.contract_unchanged);
            // P1 #5: Watch auto-ship requires Receipt v2 AND requires prompt_space for non-unchanged-contract code_space:auto work!
            if receipt_raw_json
                .as_ref()
                .and_then(|v| v.get("schema"))
                .and_then(Value::as_str)
                != Some("pdd.autopilot.receipt.v2")
            {
                real_receipt.ok = false;
                real_receipt.violations.push(super::gates::GateViolation {
                    code: "receipt_v2_required".to_string(),
                    message: "Watch shipping requires pdd.autopilot.receipt.v2 with Full-Flow Live Coverage Audit.".to_string(),
                    path: None,
                });
            } else if pr_policy.code_space == "auto"
                && !is_unchanged_bug
                && receipt_raw_json
                    .as_ref()
                    .and_then(|v| v.get("prompt_space"))
                    .is_none()
            {
                real_receipt.ok = false;
                real_receipt.violations.push(super::gates::GateViolation {
                    code: "missing_prompt_space_proof".to_string(),
                    message: "code_space: auto requires prompt_space ancestor proof in Receipt v2 for non-bug work.".to_string(),
                    path: None,
                });
            }

            let declared_surfaces: Vec<String> = linked_dec
                .map(|d| d.surface_delta.clone())
                .unwrap_or_default();
            let observed_surfaces = match (pr_base_sha.as_deref(), pr_diff_sha.as_deref()) {
                (Some(bs), Some(ds)) => match detect_observed_surface_delta(root, bs, ds) {
                    Ok(v) => v,
                    Err(e) => {
                        real_receipt.ok = false;
                        real_receipt.violations.push(super::gates::GateViolation {
                            code: "surface_diff_failed".to_string(),
                            message: e,
                            path: None,
                        });
                        Vec::new()
                    }
                },
                _ => {
                    real_receipt.ok = false;
                    Vec::new()
                }
            };

            // P0 #4: Under code_space: on_demand, non-unchanged-contract PRs MUST wait for human approval (never auto-merge!)
            let force_human_stage_hold = pr_policy.code_space == "on_demand" && !is_unchanged_bug;

            let sc = ship_check_with_surfaces(
                &pr_policy,
                &real_receipt,
                pr.ci_state == "green",
                profile.mode,
                effective_draft_only || force_human_stage_hold,
                &declared_surfaces,
                &observed_surfaces,
            );
            if let Some(card) = sc.inbox_card {
                append_inbox_card(state_dir, &card);
                let mut track = load_pr_track(state_dir, pr_num);
                track.ship_card_posted_sha = Some(pr.head_sha.clone());
                save_pr_track(state_dir, pr_num, &track);
                dispatched.push(action.clone());
            } else if sc.ok && sc.decision == "ship" && !effective_draft_only {
                if pr.draft {
                    let ready_ok = build_gh_command(opts)
                        .args(["pr", "ready", &pr_num.to_string(), "--repo", repo])
                        .status()
                        .is_ok_and(|s| s.success());
                    github_writes.fetch_add(1, Ordering::Relaxed);
                    if !ready_ok {
                        triage_errors.push(format!("PR #{pr_num}: gh pr ready failed"));
                        continue;
                    }
                }
                let merge_ok = build_gh_command(opts)
                    .args([
                        "pr",
                        "merge",
                        &pr_num.to_string(),
                        "--repo",
                        repo,
                        "--squash",
                        "--match-head-commit",
                        &pr.head_sha,
                    ])
                    .status()
                    .is_ok_and(|s| s.success());
                github_writes.fetch_add(1, Ordering::Relaxed);
                if merge_ok {
                    dispatched.push(action.clone());
                } else {
                    triage_errors.push(format!("PR #{pr_num}: gh pr merge failed"));
                }
            } else {
                let codes: Vec<&str> = sc.violations.iter().map(|v| v.code.as_str()).collect();
                let mut track = load_pr_track(state_dir, pr_num);
                track.ship_blocked_sha = Some(pr.head_sha.clone());
                save_pr_track(state_dir, pr_num, &track);
                append_inbox_card(
                    state_dir,
                    &format!(
                        "[BLOCKED] PR #{pr_num} ({}) failed ship-check: {:?}",
                        pr.head_sha, codes
                    ),
                );
                triage_errors.push(format!("PR #{pr_num}: ship-check blocked ({codes:?})"));
            }
            continue;
        }

        if action.kind == "repair" {
            if let Some(pr_num) = action.pr {
                let mut track = load_pr_track(state_dir, pr_num);
                track.repair_rounds += 1;
                if let Some(pr_rec) = snapshot.pull_requests.iter().find(|p| p.number == pr_num) {
                    track.repair_rounds_sha = pr_rec.head_sha.clone();
                }
                save_pr_track(state_dir, pr_num, &track);
            }
        }
        if action.kind == "review" {
            if let Some(pr_num) = action.pr {
                if let Some(pr_rec) = snapshot.pull_requests.iter().find(|p| p.number == pr_num) {
                    let mut track = load_pr_track(state_dir, pr_num);
                    if !track
                        .review_attempts_sha
                        .eq_ignore_ascii_case(&pr_rec.head_sha)
                    {
                        track.review_attempts_sha = pr_rec.head_sha.clone();
                        track.review_attempts = 1;
                    } else {
                        track.review_attempts += 1;
                    }
                    save_pr_track(state_dir, pr_num, &track);
                }
            }
        }

        let dec = action
            .issue
            .and_then(|n| decisions.iter().find(|d| d.issue == n));
        let dk = dec.map(|d| d.decision_key.as_str()).unwrap_or("");

        // P1-5: Never pass an untrusted outsider issue on a public repo to a full-access builder
        // until a trusted maintainer comments on it!
        if matches!(action.kind.as_str(), "build" | "resume") {
            if let Some(iss_num) = action.issue {
                if !build_authorized_by_issue
                    .get(&iss_num)
                    .copied()
                    .unwrap_or(true)
                {
                    let mut att = load_unit_attempts(state_dir, &iss_num.to_string(), dk);
                    if !att.approval_card_posted {
                        append_inbox_card(
                            state_dir,
                            &format!(
                                "[APPROVAL] Issue #{iss_num} was authored by an external account on public repo `{repo}`; post a maintainer comment to authorize write-access build."
                            ),
                        );
                        att.approval_card_posted = true;
                        save_unit_attempts(state_dir, &iss_num.to_string(), &att);
                    }
                    continue;
                }
            }
        }

        let prev_attempts = if action.pr.is_none() && !dk.is_empty() {
            load_unit_attempts(state_dir, &action.unit, dk).attempts
        } else {
            0
        };
        let next_attempt = action.attempt.unwrap_or(1).max(prev_attempts + 1);

        let pr_rec_opt = action
            .pr
            .and_then(|pn| snapshot.pull_requests.iter().find(|p| p.number == pn));
        let pr_branch = pr_rec_opt.map(|p| p.branch.as_str());
        let pr_head_sha = pr_rec_opt.map(|p| p.head_sha.as_str());
        match spawn_action_worker(
            opts,
            root,
            repo,
            &base_ref,
            &base_sha,
            pr_branch,
            pr_head_sha,
            prd_md.as_deref(),
            state_dir,
            action,
            dec,
            &policy,
            effective_draft_only,
            &profile.reviewer_cli,
            next_attempt,
        ) {
            Ok((lock_path, exit_path)) => {
                spawned_handles.push((
                    action.unit.clone(),
                    action.kind.clone(),
                    dk.to_string(),
                    next_attempt,
                    lock_path,
                    exit_path,
                ));
                dispatched.push(action.clone());
            }
            Err(err) => {
                triage_errors.push(format!("Unit {} spawn refused: {err}", action.unit));
            }
        }
    }

    if cfg.once && !spawned_handles.is_empty() {
        let wait_start = Instant::now();
        let max_wait = Duration::from_secs(
            policy
                .timeout_minutes
                .map(|m| (m as u64).saturating_mul(60))
                .unwrap_or(DEFAULT_DEADLINE_SECS)
                + 30,
        );
        thread::sleep(Duration::from_millis(150));
        while wait_start.elapsed() < max_wait {
            let still_running = spawned_handles
                .iter()
                .any(|(_, _, _, _, lock_path, exit_path)| {
                    !exit_path.is_file() && probe_lease_locked(lock_path)
                });
            if !still_running {
                break;
            }
            thread::sleep(Duration::from_millis(200));
        }
        // Record completed attempt counts & exit-4 breaker immediately after --once workers settle
        for (unit, phase, dk, attempt, _, exit_path) in &spawned_handles {
            if let Ok(raw) = fs::read_to_string(exit_path) {
                if let Ok(val) = serde_json::from_str::<Value>(&raw) {
                    let ec = val.get("exit_code").and_then(Value::as_i64).unwrap_or(0);
                    if val
                        .get("preflight_blocked")
                        .and_then(Value::as_bool)
                        .unwrap_or(false)
                    {
                        if let Some(pr_num) =
                            unit.strip_prefix("pr-").and_then(|s| s.parse::<u64>().ok())
                        {
                            let mut track = load_pr_track(state_dir, pr_num);
                            if phase == "repair" {
                                track.repair_rounds = track.repair_rounds.saturating_sub(1);
                            } else if phase == "review" {
                                track.review_attempts = track.review_attempts.saturating_sub(1);
                            }
                            save_pr_track(state_dir, pr_num, &track);
                        }
                        let unit_safe = sanitize_slug(unit);
                        let _ = fs::remove_file(leases_dir.join(format!("{unit_safe}.lease.json")));
                        let _ = fs::remove_file(leases_dir.join(format!("{unit_safe}.lease.lock")));
                        let _ = fs::remove_file(exit_path);
                        continue;
                    }
                    if ec == 4 {
                        trip_host_breaker(&profile.state_root, &mut breaker);
                        host_state.hosted_access_ineligible = true;
                    }
                    if !dk.is_empty() && !unit.starts_with("pr-") {
                        let mut att = load_unit_attempts(state_dir, unit, dk);
                        att.attempts = att.attempts.max(*attempt);
                        att.last_exit_code = Some(ec);
                        save_unit_attempts(state_dir, unit, &att);
                    }
                }
            }
        }
    }

    let mut final_leases = load_leases(&leases_dir);
    for iss in &snapshot.issues {
        let att = load_unit_attempts(state_dir, &iss.number.to_string(), &iss.decision_key);
        let tf = load_triage_failures(state_dir, iss.number, &iss.decision_key);
        if !iss.has_open_pr
            && (att.attempts >= MAX_LEASE_ATTEMPTS || tf.failures >= MAX_TRIAGE_FAILURES)
            && !final_leases
                .iter()
                .any(|l| l.issues.contains(&iss.number) && l.locked)
        {
            final_leases.retain(|l| !l.issues.contains(&iss.number));
            final_leases.push(LeaseRecord {
                schema: LEASE_SCHEMA_V1.to_string(),
                unit: iss.number.to_string(),
                issues: vec![iss.number],
                phase: "parked".to_string(),
                attempt: MAX_LEASE_ATTEMPTS,
                decision_key: iss.decision_key.clone(),
                branch: format!("pdd/issue-{}", iss.number),
                worktree: String::new(),
                started_at: Utc::now().to_rfc3339(),
                deadline: Utc::now().to_rfc3339(),
                exit_record: String::new(),
                locked: false,
                has_exit_record: false,
            });
        }
    }
    let final_plan = plan_tick(
        &snapshot,
        &final_leases,
        &decisions,
        &watch_policy,
        slots,
        &host_state,
    );
    let stall_state = update_stall_state(state_dir, &final_plan);

    // Measure actual accounted issues (never hardcoded 0!)
    let mut accounted_issues = BTreeSet::new();
    for a in &final_plan.actions {
        if a.pr.is_none() {
            if let Some(i) = a.issue {
                accounted_issues.insert(i);
            }
        }
    }
    for w in &final_plan.waiting {
        if w.pr.is_none() {
            if let Some(i) = w.issue {
                accounted_issues.insert(i);
            }
        }
    }
    let measured_swallowed = snapshot.issues.len().saturating_sub(accounted_issues.len());
    let measured_github_writes = github_writes.load(Ordering::Relaxed);

    let shadow_breakdown = if cfg.shadow {
        let mut rows = Vec::new();
        let mut ready_bugs = 0usize;
        let mut ready_enh = 0usize;
        let mut ready_adapted = 0usize;
        let mut cross_repo = 0usize;
        let mut needs_person = 0usize;
        let mut settled_cnt = 0usize;
        let mut has_open_pr_cnt = 0usize;
        let mut undecided_cnt = 0usize;

        for iss in &snapshot.issues {
            let title = raw_issue_map
                .get(&iss.number)
                .and_then(|v| v.get("title"))
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            let dec = decisions
                .iter()
                .find(|d| d.issue == iss.number && d.decision_key == iss.decision_key);
            if iss.has_open_pr {
                has_open_pr_cnt += 1;
                rows.push(ShadowIssueReport {
                    issue: iss.number,
                    title,
                    state: "waiting".into(),
                    verdict: Some("has-open-pr".into()),
                    kind: None,
                    adapted: false,
                    target: None,
                    cites_count: 0,
                    reason: "open_pr_exists".into(),
                });
            } else if let Some(d) = dec {
                match d.verdict.as_str() {
                    "ready" => {
                        if d.kind.as_deref() == Some("bug") {
                            ready_bugs += 1;
                        } else if d.adapted {
                            ready_adapted += 1;
                        } else {
                            ready_enh += 1;
                        }
                    }
                    "cross-repo" => cross_repo += 1,
                    "needs-person" => needs_person += 1,
                    "settled" => settled_cnt += 1,
                    _ => {}
                }
                rows.push(ShadowIssueReport {
                    issue: iss.number,
                    title,
                    state: d.verdict.clone(),
                    verdict: Some(d.verdict.clone()),
                    kind: d.kind.clone(),
                    adapted: d.adapted,
                    target: d.target.clone(),
                    cites_count: d.cites.len(),
                    reason: d.plan.clone(),
                });
            } else {
                undecided_cnt += 1;
                rows.push(ShadowIssueReport {
                    issue: iss.number,
                    title,
                    state: "undecided".into(),
                    verdict: None,
                    kind: None,
                    adapted: false,
                    target: None,
                    cites_count: 0,
                    reason: "awaiting_triage_slot".into(),
                });
            }
        }
        let report = json!({
            "repo": repo,
            "shadow": true,
            "github_writes": measured_github_writes,
            "total_open_issues": snapshot.issues.len(),
            "open_prs_fetched": raw_prs.len(),
            "has_open_pr": has_open_pr_cnt,
            "ready_bugs": ready_bugs,
            "ready_enhancements": ready_enh,
            "ready_adapted": ready_adapted,
            "cross_repo": cross_repo,
            "needs_person": needs_person,
            "settled": settled_cnt,
            "undecided": undecided_cnt,
            "swallowed": measured_swallowed,
            "issues": rows,
        });
        let _ = atomic_write_json(&state_dir.join("shadow-report.json"), &report);
        Some(report)
    } else {
        None
    };

    Ok(json!({
        "schema_version": "pdd.autopilot-watch-tick.v1",
        "ok": policy.ok,
        "repo": repo,
        "base_ref": base_ref,
        "mode": effective_mode,
        "code_space": policy.code_space,
        "draft_only": effective_draft_only,
        "shadow": cfg.shadow,
        "etag_hit": etag_hit,
        "github_writes": measured_github_writes,
        "swallowed": measured_swallowed,
        "policy_violations": policy.violations,
        "policy_warnings": policy.warnings,
        "prd_tokens": policy.prd_tokens,
        "slots": slots,
        "dispatched": dispatched,
        "plan": plan,
        "final_summary": final_plan.summary,
        "stalled": stall_state.stalled,
        "host_breaker": host_state.hosted_access_ineligible,
        "triage_errors": triage_errors,
        "shadow_breakdown": shadow_breakdown,
    }))
}

pub(crate) fn run_watch(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let as_json = plan.options.get("--json").is_some_and(OptionValue::is_flag);
    let once = plan.options.get("--once").is_some_and(OptionValue::is_flag);
    let shadow = plan
        .options
        .get("--shadow")
        .is_some_and(OptionValue::is_flag);
    let install = plan
        .options
        .get("--install")
        .is_some_and(OptionValue::is_flag);
    let uninstall = plan
        .options
        .get("--uninstall")
        .is_some_and(OptionValue::is_flag);
    let draft_only_cli = plan
        .options
        .get("--draft-only")
        .is_some_and(OptionValue::is_flag);

    if install && uninstall {
        return refuse(
            as_json,
            "invalid_arguments",
            "Cannot pass both --install and --uninstall.",
            2,
        );
    }

    let shadow_prd = plan
        .options
        .get("--shadow-prd")
        .and_then(OptionValue::as_str)
        .map(|s| opts.cwd.join(s));
    if shadow_prd.is_some() && !shadow {
        return refuse(
            as_json,
            "invalid_arguments",
            "--shadow-prd is allowed only with --shadow.",
            2,
        );
    }

    let max_concurrent_override = match plan
        .options
        .get("--max-concurrent")
        .and_then(OptionValue::as_str)
    {
        Some(raw) => match raw.parse::<usize>() {
            Ok(n) if (1..=16).contains(&n) => Some(n),
            _ => {
                return refuse(
                    as_json,
                    "invalid_arguments",
                    "--max-concurrent must be an integer from 1 to 16.",
                    2,
                );
            }
        },
        None => None,
    };

    let interval_secs = match plan.options.get("--interval").and_then(OptionValue::as_str) {
        Some(raw) => match raw.parse::<u64>() {
            Ok(n) if n >= 1 => n,
            _ => {
                return refuse(
                    as_json,
                    "invalid_arguments",
                    "--interval must be a positive integer number of seconds.",
                    2,
                );
            }
        },
        None => DEFAULT_INTERVAL_SECS,
    };

    let cfg = WatchConfig {
        once,
        shadow,
        shadow_prd,
        install,
        uninstall,
        max_concurrent_override,
        draft_only_cli,
        interval_secs,
        as_json,
    };

    let Some(root) = git_root(opts.cwd) else {
        return refuse(as_json, "not_git_repo", "Run inside a Git repository.", 1);
    };
    let repo = match resolve_repo_name(&root, opts) {
        Ok(r) => r,
        Err(e) => return refuse(as_json, "invalid_repo", &e, 1),
    };

    if cfg.install {
        return install_supervisor(opts, &root, &repo, &cfg);
    }
    if cfg.uninstall {
        return uninstall_supervisor(opts, &repo, &cfg);
    }

    let Ok(initial_profile) = Profile::load(opts) else {
        return refuse(as_json, "invalid_profile", INVALID_PROFILE_MESSAGE, 1);
    };

    let state_dir = initial_profile.state_root.join(sanitize_slug(&repo));
    if let Err(e) = fs::create_dir_all(&state_dir) {
        return refuse(
            as_json,
            "state_dir_failed",
            &format!("Cannot create {}: {e}", state_dir.display()),
            1,
        );
    }

    let watch_lock_path = state_dir.join("watch.lock");
    let watch_lock = match File::options()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(&watch_lock_path)
    {
        Ok(f) => f,
        Err(e) => {
            return refuse(
                as_json,
                "lock_failed",
                &format!("Cannot open {}: {e}", watch_lock_path.display()),
                1,
            );
        }
    };
    match watch_lock.try_lock() {
        Ok(()) => {}
        Err(TryLockError::WouldBlock) => {
            if as_json {
                let payload = json!({
                    "ok": true,
                    "status": "already_running",
                    "repo": repo,
                });
                let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
            } else {
                let _ = write_stdout_epipe_safe(&format!(
                    "Autopilot watch is already running for {repo}.\n"
                ));
            }
            return 0;
        }
        Err(TryLockError::Error(e)) => {
            return refuse(as_json, "lock_failed", &format!("watch.lock error: {e}"), 1);
        }
    }

    let start_exe_sig = exe_signature();

    loop {
        // Reload operator profile on EVERY tick so mode: auto -> observe takes effect immediately!
        let Ok(profile) = Profile::load(opts) else {
            if cfg.once {
                let _ = watch_lock.unlock();
                return refuse(as_json, "invalid_profile", INVALID_PROFILE_MESSAGE, 1);
            }
            write_stderr_safe(&format!("{INVALID_PROFILE_MESSAGE}\n"));
            thread::sleep(Duration::from_secs(cfg.interval_secs));
            continue;
        };

        match run_single_tick(opts, &root, &repo, &profile, &state_dir, &cfg) {
            Ok(report) => {
                if as_json {
                    let pretty =
                        serde_json::to_string_pretty(&report).unwrap_or_else(|_| "{}".to_string());
                    let _ = write_stdout_epipe_safe(&format!("{pretty}\n"));
                } else {
                    let sum = &report["final_summary"];
                    let _ = write_stdout_epipe_safe(&format!(
                        "Autopilot watch tick ({repo}, mode={}, shadow={}, etag_304={}): open={} acting={} running={} waiting={} settled={} parked={}\n",
                        report["mode"].as_str().unwrap_or("observe"),
                        cfg.shadow,
                        report["etag_hit"].as_bool().unwrap_or(false),
                        sum["total_open_issues"].as_u64().unwrap_or(0),
                        sum["acting"].as_u64().unwrap_or(0),
                        sum["running"].as_u64().unwrap_or(0),
                        sum["waiting"].as_u64().unwrap_or(0),
                        sum["settled"].as_u64().unwrap_or(0),
                        sum["parked"].as_u64().unwrap_or(0),
                    ));
                }
                if cfg.once {
                    let _ = watch_lock.unlock();
                    return if report["ok"].as_bool().unwrap_or(false) {
                        0
                    } else {
                        1
                    };
                }
            }
            Err(err) => {
                if cfg.once {
                    let _ = watch_lock.unlock();
                    return refuse(as_json, "watch_tick_failed", &err, 1);
                }
                write_stderr_safe(&format!("pdd autopilot watch tick error: {err}\n"));
            }
        }

        if start_exe_sig.is_some() && exe_signature() != start_exe_sig {
            let _ = watch_lock.unlock();
            return 0;
        }
        thread::sleep(Duration::from_secs(cfg.interval_secs));
    }
}

pub(crate) fn read_live_watch_status(
    root: &Path,
    profile: &Profile,
    opts: &RunCliOptions<'_>,
) -> Option<Value> {
    let repo = resolve_repo_name(root, opts).ok()?;
    let state_dir = profile.state_root.join(sanitize_slug(&repo));
    let state_path = state_dir.join("watch-state.json");
    let raw = fs::read_to_string(&state_path).ok()?;
    let parsed: WatchProgressState = serde_json::from_str(&raw).ok()?;
    let leases = load_leases(&state_dir.join("leases"));
    let running = leases
        .iter()
        .filter(|l| settle_lease(l).state == "running")
        .count();
    let parked = leases
        .iter()
        .filter(|l| settle_lease(l).state == "parked")
        .count();
    Some(json!({
        "repo": repo,
        "running_workers": running,
        "parked_units": parked,
        "stalled": parsed.stalled,
        "last_tick_at": parsed.last_tick_at,
        "last_progress_at": parsed.last_progress_at,
        "summary": parsed.last_summary,
    }))
}

#[cfg(test)]
#[path = "watch_tests.rs"]
mod review_ingest_tests;
