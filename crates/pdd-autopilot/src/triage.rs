// Prompt: prompts/autopilot/rust-triage.prompt.md

use crate::breaker::now_ms;
use crate::claims::{
    filter_trusted_comments, filter_trusted_comments_with_cache, GhClient, PinnedRepo,
};
use crate::cli_helpers::{
    fmt_comments, is_open_issue, list_recent_commits, make_reply, read_git, run_stage_with_bundle,
    AutopilotCommandInput, AutopilotCommandReply,
};
use crate::ledger::append_ledger_entry;
use crate::parallel::{
    evaluate_machine_headroom, extract_touched_files, has_file_conflict, read_active_workers,
    ResourceLimits, WorkerScope,
};
use crate::redaction::redact_outbound;
use crate::run_bundle::{stage_relative, RunBundle};
use crate::runner::{remove_issue_worktree, run_git_env};
use crate::workflow::WorkflowConfig;
use pdd_infra::fs_safe::{
    assert_safe_private_dir, read_safe_utf8, short_hash, write_atomic_private,
};
use pdd_infra::github::{GithubEtagCache, GithubLedger, GithubLedgerEntry};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub(crate) const NOTICE_MARKER: &str = "<!-- pdd:triage-notice -->";

const BUCKETS: [&str; 6] = [
    "ready",
    "needs_beef",
    "group_together",
    "duplicate",
    "conflict",
    "out_of_scope",
];

pub(crate) fn refresh_origin_base(input: &AutopilotCommandInput<'_>) -> Result<(), String> {
    let detected;
    let base = match input.base_ref {
        Some(base) => base,
        None => {
            detected = crate::workflow::detect_origin_branch(input.cwd);
            &detected
        }
    };
    let tracking = crate::workflow::normalize_base_ref(base).map_err(|err| err.message)?;
    let branch = tracking.strip_prefix("origin/").unwrap_or(&tracking);
    let refspec = format!("+refs/heads/{branch}:refs/remotes/{tracking}");
    let args = [
        "-c",
        "credential.helper=!gh auth git-credential",
        "fetch",
        "--no-tags",
        "--no-recurse-submodules",
        "--no-write-fetch-head",
        "--no-auto-maintenance",
        "origin",
        &refspec,
    ]
    .map(str::to_owned);
    let mut env = input.env.clone();
    env.insert("GIT_TERMINAL_PROMPT".into(), "0".into());
    let result = crate::providers::run_bounded_subprocess(
        "git",
        &args,
        input.cwd,
        &env,
        "",
        30_000,
        None,
        500,
        64 * 1024,
        None,
        None,
    );
    if result.exit_code != Some(0) {
        let detail = result
            .spawn_error
            .as_deref()
            .unwrap_or(result.stderr.trim());
        return Err(if result.timed_out {
            format!("Timed out fetching {tracking}")
        } else if detail.is_empty() {
            format!("Could not fetch {tracking}")
        } else {
            format!(
                "Could not fetch {tracking}: {}",
                redact_outbound(detail, &[])
            )
        });
    }
    Ok(())
}

pub(crate) fn list_pages(
    gh: &dyn GhClient,
    state: &Path,
    repo: &PinnedRepo,
    resource: &str,
    suffix: &str,
    limit: usize,
) -> Result<Vec<Value>, String> {
    list_pages_until(gh, state, repo, resource, suffix, limit, None)
}

pub(crate) fn list_pages_until(
    gh: &dyn GhClient,
    state: &Path,
    repo: &PinnedRepo,
    resource: &str,
    suffix: &str,
    limit: usize,
    oldest_update: Option<chrono::DateTime<chrono::Utc>>,
) -> Result<Vec<Value>, String> {
    let now = now_ms();
    let ledger = GithubLedger::new(state, &repo.full_name);
    let mut cache = GithubEtagCache::new(state, &repo.full_name);
    let mut items = Vec::new();
    for page in 1.. {
        let path = format!(
            "repos/{}/{resource}?{suffix}per_page=100&page={page}",
            repo.full_name
        );
        let cached = cache.get(&path, now);
        let tag = cached.as_ref().map(|entry| entry.etag.as_str());
        let response = gh.conditional_page(&path, tag).map_err(|e| e.message)?;
        let rate = response.rate.as_ref();
        ledger.record(GithubLedgerEntry {
            at: now_ms(),
            api: "rest".into(),
            purpose: "claims".into(),
            status: Some(response.status),
            conditional: Some(tag.is_some()),
            resource: rate.map(|rate| rate.resource.clone()),
            remaining: rate.map(|rate| rate.remaining),
            limit: rate.and_then(|rate| rate.limit),
            reset_at: rate.and_then(|rate| rate.reset_at),
            repo: None,
        });
        let (body, links) = if response.status == 304 {
            let saved = cached.ok_or("GitHub returned 304 without a saved page")?;
            (saved.body, saved.next)
        } else {
            let rows: Vec<Value> = serde_json::from_str(&response.body)
                .map_err(|err| format!("Invalid GitHub {resource} page: {err}"))?;
            let body = crate::redaction::redact_json_line(&json!(rows), &[]);
            let links = response.link.unwrap_or_default();
            if let Some(etag) = response.etag {
                cache.set(&path, etag, body.clone(), links.clone(), now);
            }
            (body, links)
        };
        let rows: Vec<Value> = serde_json::from_str(&body)
            .map_err(|err| format!("Invalid cached GitHub {resource} page: {err}"))?;
        let reached_cutoff = oldest_update.is_some_and(|cutoff| {
            rows.last()
                .and_then(|row| row["updated_at"].as_str())
                .and_then(|date| chrono::DateTime::parse_from_rfc3339(date).ok())
                .is_some_and(|date| date < cutoff)
        });
        items.extend(rows);
        if reached_cutoff || items.len() >= limit || !links.contains("rel=\"next\"") {
            break;
        }
    }
    cache.save(now);
    Ok(items)
}

pub(crate) fn is_autopilot_pr(pull: &Value, repo: &PinnedRepo) -> bool {
    pull["state"]
        .as_str()
        .is_none_or(|s| s.eq_ignore_ascii_case("open"))
        && pull["merged"].as_bool() != Some(true)
        && pull["merged_at"].is_null()
        && pull
            .pointer("/head/repo/full_name")
            .and_then(Value::as_str)
            .is_some_and(|name| name.eq_ignore_ascii_case(&repo.full_name))
        && pull
            .pointer("/head/ref")
            .and_then(Value::as_str)
            .is_some_and(|branch| {
                branch.starts_with("pdd/issue-") || branch.starts_with("autopilot/issue-")
            })
}

fn queue_path(repo: &PinnedRepo) -> String {
    format!("{}.json", short_hash(&repo.full_name.to_ascii_lowercase()))
}

pub(crate) fn read_review_queue(state: &Path, repo: &PinnedRepo) -> Vec<Value> {
    read_safe_utf8(
        &state.join("review-queue"),
        &queue_path(repo),
        8 * 1024 * 1024,
    )
    .and_then(|raw| serde_json::from_str(&raw).ok())
    .unwrap_or_default()
}

pub(crate) fn queue_reviews(
    gh: &dyn GhClient,
    state: &Path,
    repo: &PinnedRepo,
    cfg: &WorkflowConfig,
    pulls: &[Value],
) -> Result<Vec<Value>, String> {
    let pulls: BTreeSet<_> = pulls
        .iter()
        .filter(|pull| is_autopilot_pr(pull, repo))
        .filter_map(|pull| pull["number"].as_u64())
        .collect();
    let previous = read_review_queue(state, repo);
    let mut queue: Vec<_> = previous
        .iter()
        .filter(|row| row["pr"].as_u64().is_some_and(|pr| pulls.contains(&pr)))
        .cloned()
        .collect();
    for pr in pulls {
        for (kind, resource) in [
            ("inline", format!("pulls/{pr}/comments")),
            ("conversation", format!("issues/{pr}/comments")),
            ("review", format!("pulls/{pr}/reviews")),
        ] {
            let Ok(rows) = list_pages(gh, state, repo, &resource, "", usize::MAX) else {
                continue;
            };
            let human: Vec<_> = rows
                .into_iter()
                .filter(|comment| {
                    comment.pointer("/user/type").and_then(Value::as_str) == Some("User")
                })
                .filter(|comment| !comment["body"].as_str().unwrap_or("").trim().is_empty())
                .collect();
            let trusted =
                filter_trusted_comments(&repo.owner, &repo.repo, &human, &cfg.trusted_users, gh);
            for comment in trusted.trusted_comments {
                let Some(id) = comment["id"].as_u64() else {
                    continue;
                };
                let updated = comment["updated_at"]
                    .as_str()
                    .or_else(|| comment["submitted_at"].as_str())
                    .unwrap_or("");
                let row = json!({"pr":pr,"comment":id,"kind":kind,"updatedAt":updated});
                if !queue.contains(&row) {
                    queue.push(row);
                }
            }
        }
    }
    if queue != previous {
        let dir = assert_safe_private_dir(
            &state.join("review-queue"),
            true,
            None,
            "Autopilot review queue",
        )?;
        write_atomic_private(
            &dir.join(queue_path(repo)),
            json!(queue).to_string().as_bytes(),
            0o700,
            0o600,
        )?;
    }
    Ok(queue)
}

pub(crate) struct Preview<'a> {
    pub input: &'a AutopilotCommandInput<'a>,
    pub gh: &'a dyn GhClient,
    pub state: &'a Path,
    pub repo: &'a PinnedRepo,
    pub cfg: &'a WorkflowConfig,
    pub provider: &'a str,
    pub as_json: bool,
    pub worktree_root: &'a Path,
    pub limits: &'a ResourceLimits,
}

struct Workspace<'a> {
    preview: &'a Preview<'a>,
    path: PathBuf,
}

impl Drop for Workspace<'_> {
    fn drop(&mut self) {
        if self.preview.input.stage_runner.is_none() {
            let env = self.preview.input.env;
            let _ = remove_issue_worktree(
                self.preview.input.cwd,
                &self.path,
                self.path.parent(),
                None,
                env,
            );
        }
    }
}

impl<'a> Preview<'a> {
    fn workspace(&'a self, bundle: &RunBundle) -> Result<Workspace<'a>, String> {
        let root = assert_safe_private_dir(self.worktree_root, true, None, "Autopilot worktree")?;
        let path = root.join(format!(
            "issue-triage-{}",
            bundle.dir().file_name().unwrap().to_string_lossy()
        ));
        if self.input.stage_runner.is_none() {
            run_git_env(
                self.input.cwd,
                &[
                    "-c",
                    "core.hooksPath=/dev/null",
                    "--no-replace-objects",
                    "worktree",
                    "add",
                    "--detach",
                    "--no-checkout",
                    path.to_str().ok_or("Non-UTF-8 worktree path")?,
                    &format!("refs/remotes/origin/{}", self.cfg.base),
                ],
                self.input.env,
            )?;
        }
        Ok(Workspace {
            preview: self,
            path,
        })
    }

    pub(crate) fn stage(
        &self,
        bundle: &RunBundle,
        worktree: &Path,
        stage: &str,
        playbook: &str,
        input: &Value,
    ) -> Result<Value, String> {
        let result = run_stage_with_bundle(
            self.input,
            stage,
            playbook,
            worktree,
            self.cfg,
            self.provider,
            !matches!(playbook, "PROMPT-SPACE.md" | "CODE-SPACE.md"),
            input,
            self.state,
            Some(bundle),
        )?;
        bundle.write_text(
            &stage_relative(stage, "agent.log")?,
            &format!(
                "{}\n{}\n{}",
                result.stdout,
                result.stderr,
                result.error.as_deref().unwrap_or("")
            ),
        )?;
        if !result.ok {
            let reason = result
                .failure
                .as_ref()
                .map(|failure| failure.bucket.as_str())
                .unwrap_or("provider");
            if reason == "outage" {
                let cooldown = crate::machine_config::machine_settings(self.input)?
                    .as_ref()
                    .and_then(|cfg| cfg["budget"]["cooldown_minutes"].as_i64())
                    .unwrap_or(15);
                let dir = assert_safe_private_dir(
                    &self.state.join("triage-backoff"),
                    true,
                    None,
                    "Autopilot triage backoff",
                )?;
                let next = self
                    .input
                    .now_override_ms
                    .unwrap_or_else(now_ms)
                    .saturating_add(cooldown * 60_000);
                write_atomic_private(
                    &dir.join(queue_path(self.repo)),
                    next.to_string().as_bytes(),
                    0o700,
                    0o600,
                )?;
            }
            return Err(format!(
                "{stage} failed ({reason}): {}",
                result.error.unwrap_or_default()
            ));
        }
        let output = result
            .json
            .filter(Value::is_object)
            .ok_or_else(|| format!("{stage} returned no JSON object"))?;
        bundle.write_json(&stage_relative(stage, "out.json")?, &output)?;
        serde_json::from_str(&crate::redaction::redact_json_line(&output, &[]))
            .map_err(|err| err.to_string())
    }

    pub(crate) fn run(
        &'a self,
        issues: &[Value],
        explicit: bool,
        queue: &[Value],
    ) -> Result<AutopilotCommandReply, String> {
        let no_pr = crate::cli_helpers::no_pr(self.input);
        let is_tick = self.input.subcommand != "cluster";
        let dry_run = crate::cli_helpers::flag_bool(self.input.flags, &["dry-run", "dryRun"]);
        let command = if is_tick { "tick" } else { "cluster" };
        let build = is_tick && no_pr && !dry_run && self.cfg.local_build.enabled;
        let deadline = read_safe_utf8(
            &self.state.join("triage-backoff"),
            &queue_path(self.repo),
            64,
        )
        .and_then(|value| value.parse::<i64>().ok())
        .unwrap_or(0);
        if !issues.is_empty() && deadline > self.input.now_override_ms.unwrap_or_else(now_ms) {
            return Ok(make_reply(
                0,
                "Triage paused for provider cooldown.",
                json!({"ok":true,"subcommand":command,"status":"throttled","reason":"quota-backoff","retryAtMs":deadline,"queue":queue}),
                self.as_json,
            ));
        }
        let bundle = RunBundle::create(self.input.env, &self.repo.full_name, no_pr)?;
        let mut quarantined = Vec::with_capacity(issues.len());
        let mut stripped = 0;
        let mut candidate_comments = BTreeMap::new();
        let mut previously_notified = BTreeSet::new();
        let mut trust_cache = BTreeMap::new();
        for issue in issues {
            let number = issue["number"].as_u64().ok_or("Issue lacks a number")?;
            let comments = if !is_tick || (dry_run && issue["comments"].as_u64() == Some(0)) {
                Vec::new()
            } else {
                list_pages(
                    self.gh,
                    self.state,
                    self.repo,
                    &format!("issues/{number}/comments"),
                    "",
                    usize::MAX,
                )?
            };
            if comments.iter().any(|comment| {
                comment["body"]
                    .as_str()
                    .is_some_and(|body| body.contains(NOTICE_MARKER))
            }) {
                previously_notified.insert(number);
            }
            let trusted = filter_trusted_comments_with_cache(
                &self.repo.owner,
                &self.repo.repo,
                &comments,
                &self.cfg.trusted_users,
                self.gh,
                &mut trust_cache,
            );
            stripped += trusted.stripped_count;
            let labels: Vec<_> = issue["labels"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|label| label.as_str().or_else(|| label["name"].as_str()))
                .collect();
            let body: String = redact_outbound(issue["body"].as_str().unwrap_or(""), &[])
                .chars()
                .take(4000)
                .collect();
            if build {
                candidate_comments.insert(number, trusted.trusted_comments.clone());
            }
            quarantined.push(json!({
                "number": number, "title":issue["title"].as_str().unwrap_or(""),
                "body":body, "labels":labels, "comments":fmt_comments(&trusted.trusted_comments),
            }));
        }
        let issue_data = if explicit {
            quarantined.first().cloned().unwrap_or(Value::Null)
        } else {
            json!(quarantined)
        };
        bundle.write_json("issue.json", &issue_data)?;
        let worker_capacity = if issues.is_empty()
            || self.input.stage_runner.is_some()
            || self.input.gh.is_some()
        {
            self.limits.max_parallel as usize
        } else {
            let active = read_active_workers(self.state, &self.repo.full_name).len();
            let capacity =
                evaluate_machine_headroom(self.input.cwd, self.worktree_root, self.limits, active);
            if !capacity.can_spawn {
                return Ok(make_reply(
                    0,
                    &capacity.summary,
                    json!({"ok":true,"subcommand":command,
                    "status":"throttled","capacity":capacity,"queue":queue}),
                    self.as_json,
                ));
            }
            capacity.allowed_new as usize
        };
        let mut plan = empty_plan();
        let mut classification = Value::Null;
        let mut shards = 0;
        if !quarantined.is_empty() {
            let workspace = self.workspace(&bundle)?;
            let tree = format!("refs/remotes/origin/{}", self.cfg.base);
            let files = read_git(
                self.input.cwd,
                &[
                    "--no-replace-objects",
                    "ls-tree",
                    "-r",
                    "--name-only",
                    &tree,
                ],
                self.input.env,
            )?;
            let context = json!({"repo":self.repo.full_name,"base_branch":self.cfg.base,
                "repo_files":files.lines().take(400).collect::<Vec<_>>(),
                "recent_commits":list_recent_commits(self.input.cwd, &self.cfg.base, self.input.env).into_iter().take(25).collect::<Vec<_>>()});
            if explicit {
                let mut payload = context.clone();
                payload["issue"] = quarantined[0].clone();
                classification = self.stage(
                    &bundle,
                    &workspace.path,
                    "classify",
                    "TRIAGE-ISSUE-CLASSIFIER.md",
                    &payload,
                )?;
                let bucket = classification["bucket"]
                    .as_str()
                    .or_else(|| classification["class"].as_str())
                    .map(|name| name.replace('-', "_"))
                    .ok_or("Classifier returned no bucket")?;
                let mut row = classification.clone();
                row["issue"] = quarantined[0]["number"].clone();
                if bucket == "group_together" {
                    row["parent"] = row["issue"].clone();
                    let siblings: BTreeSet<u64> = row["group_with"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .filter_map(Value::as_u64)
                        .filter(|number| *number > 0 && Some(*number) != row["issue"].as_u64())
                        .collect();
                    row["children"] = json!(siblings);
                }
                plan[bucket.as_str()]
                    .as_array_mut()
                    .ok_or("Classifier returned an unknown bucket")?
                    .push(row);
                shards = 1;
            } else {
                let groups = if quarantined.len() > 30 {
                    let titles: Vec<_> = quarantined.iter().map(|row| json!({"number":row["number"],"title":row["title"],"labels":row["labels"]})).collect();
                    let output = self.stage(
                        &bundle,
                        &workspace.path,
                        "topic-shard",
                        "TOPIC-SHARDER.md",
                        &json!({"repo":self.repo.full_name,"open_issues":titles}),
                    )?;
                    partition(&quarantined, &output)
                } else {
                    vec![quarantined.clone()]
                };
                shards = groups.len();
                let mut first = 0;
                for batch in groups.chunks(worker_capacity.max(1)) {
                    let outputs = std::thread::scope(|scope| {
                        let handles: Vec<_> = batch
                            .iter()
                            .enumerate()
                            .map(|(index, group)| {
                                let mut payload = context.clone();
                                payload["open_issues"] = json!(group);
                                let stage = if shards == 1 {
                                    "cluster".into()
                                } else {
                                    format!("cluster-{}", first + index + 1)
                                };
                                let bundle = &bundle;
                                let path = &workspace.path;
                                scope.spawn(move || {
                                    self.stage(
                                        bundle,
                                        path,
                                        &stage,
                                        "TRIAGE-BACKLOG-PLANNER.md",
                                        &payload,
                                    )
                                })
                            })
                            .collect();
                        handles
                            .into_iter()
                            .map(|handle| {
                                handle
                                    .join()
                                    .map_err(|_| "Planner worker failed".to_owned())?
                            })
                            .collect::<Result<Vec<_>, _>>()
                    })?;
                    for (output, group) in outputs.iter().zip(batch) {
                        merge_plan(&mut plan, output, group);
                    }
                    first += batch.len();
                }
            }
            flag_collisions(
                &mut plan,
                read_active_workers(self.state, &self.repo.full_name)
                    .into_iter()
                    .map(|worker| WorkerScope {
                        issue: Some(worker.issue),
                        touched_files: worker.touched_files,
                        worktree_path: Some(worker.worktree_path),
                    })
                    .collect(),
            );
        }
        if is_tick && (!dry_run || no_pr) {
            self.record_dispositions(&bundle, &plan, issues, &previously_notified, dry_run, build)?;
        }
        let builds = if build {
            crate::local_build::run(
                self,
                &plan,
                issues,
                &quarantined,
                &candidate_comments,
                &previously_notified,
                &bundle,
                worker_capacity,
            )?
        } else {
            Vec::new()
        };
        let mut report = json!({"ok":true,"subcommand":command,"status":if issues.is_empty() {"idle"} else {"triaged"},
            "repo":self.repo.full_name,"dryRun":dry_run,"noPr":no_pr,"runDir":bundle.dir(),"shards":shards,
            "plan":plan,"queue":queue,"strippedUntrustedComments":stripped,"linked":[]});
        if explicit && !issues.is_empty() {
            report["classification"] = classification;
            report["issue"] = issues[0]["number"].clone();
        }
        let failed = builds
            .iter()
            .any(|result| result["status"] == "build-failed");
        if build {
            report["ok"] = json!(!failed);
            report["builds"] = json!(builds);
            if explicit {
                if let Some(status) = builds.first().and_then(|result| result.get("status")) {
                    report["status"] = status.clone();
                }
            }
            bundle.write_json("summary.json", &report)?;
        } else {
            bundle.write_json("summary.json", &plan)?;
        }
        let counts = BUCKETS
            .iter()
            .map(|key| format!("{key}={}", plan[key].as_array().map_or(0, Vec::len)))
            .collect::<Vec<_>>();
        Ok(make_reply(
            i32::from(failed),
            &format!(
                "Triaged {} issue(s) across {shards} shard(s). {}\nEvidence: {}",
                issues.len(),
                counts.join(", "),
                bundle.dir().display()
            ),
            report,
            self.as_json,
        ))
    }

    fn record_dispositions(
        &self,
        bundle: &RunBundle,
        plan: &Value,
        issues: &[Value],
        previously_notified: &BTreeSet<u64>,
        dry_run: bool,
        build: bool,
    ) -> Result<(), String> {
        for bucket in ["duplicate", "needs_beef", "out_of_scope"] {
            if build && bucket == "needs_beef" {
                continue;
            }
            for row in plan[bucket].as_array().into_iter().flatten() {
                let Some(number) = row["issue"].as_u64() else {
                    continue;
                };
                if bucket == "out_of_scope" {
                    if dry_run {
                        continue;
                    }
                    let issue = issues.iter().find(|issue| issue["number"] == number);
                    let event = json!({"event":"tick","status":"out-of-scope","issue":number,"noPr":bundle.no_pr(),
                        "issueUpdatedAt":issue.and_then(|value| value["updated_at"].as_str()),
                        "hadLabel":issue.is_some_and(|value| crate::cli_helpers::has_label(value, &self.cfg.label.to_ascii_lowercase()))});
                    append_ledger_entry(
                        Some(self.state),
                        &self.repo.full_name,
                        event.as_object().unwrap(),
                        self.input.now_override_ms,
                        self.input.env,
                        &[],
                    )?;
                    continue;
                }
                if row["unclassified"] == true || previously_notified.contains(&number) {
                    continue;
                }
                let body = if bucket == "duplicate" {
                    let Some(target) = row["duplicate_of"]
                        .as_u64()
                        .filter(|target| *target != 0 && *target != number)
                    else {
                        continue;
                    };
                    format!("This appears to duplicate #{target}.")
                } else {
                    "Could you share the expected behavior and a short example or reproduction?"
                        .to_owned()
                };
                let path = format!("repos/{}/issues/{number}/comments", self.repo.full_name);
                let body = format!("{body}\n\n{NOTICE_MARKER}");
                if bundle.no_pr() {
                    let action = json!({"method":"POST","path":path,"issue":number,"bucket":bucket,"body":body});
                    bundle.record_would_be_write(action.as_object().unwrap().clone())?;
                } else if !dry_run {
                    self.gh
                        .rest("POST", &path, Some(&json!({"body":body})))
                        .map_err(|err| err.message)?;
                }
            }
        }
        Ok(())
    }
}

pub(crate) fn open_issues(
    gh: &dyn GhClient,
    state: &Path,
    repo: &PinnedRepo,
    limit: usize,
) -> Result<Vec<Value>, String> {
    let mut seen = BTreeSet::new();
    Ok(
        list_pages(gh, state, repo, "issues", "state=open&", usize::MAX)?
            .into_iter()
            .filter(is_open_issue)
            .filter(|issue| seen.insert(issue["number"].as_u64()))
            .take(limit)
            .collect(),
    )
}

fn empty_plan() -> Value {
    let mut plan = json!({"dependencies":[]});
    for key in BUCKETS {
        plan[key] = json!([]);
    }
    plan
}

fn partition(issues: &[Value], output: &Value) -> Vec<Vec<Value>> {
    let mut remaining: BTreeMap<_, _> = issues
        .iter()
        .filter_map(|issue| Some((issue["number"].as_u64()?, issue.clone())))
        .collect();
    let mut groups = Vec::new();
    for shard in output["shards"].as_array().into_iter().flatten() {
        let rows: Vec<_> = shard["issues"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|number| remaining.remove(&number.as_u64()?))
            .collect();
        groups.extend(rows.chunks(20).map(<[Value]>::to_vec));
    }
    let unassigned: Vec<_> = remaining.into_values().collect();
    groups.extend(unassigned.chunks(20).map(<[Value]>::to_vec));
    groups
}

fn merge_plan(plan: &mut Value, output: &Value, shard: &[Value]) {
    let mut remaining: BTreeSet<_> = shard
        .iter()
        .filter_map(|issue| issue["number"].as_u64())
        .collect();
    for key in [
        "group_together",
        "ready",
        "needs_beef",
        "duplicate",
        "conflict",
        "out_of_scope",
    ] {
        for row in output[key].as_array().into_iter().flatten() {
            let group = key == "group_together";
            let Some(number) = row[if group { "parent" } else { "issue" }].as_u64() else {
                continue;
            };
            if !remaining.contains(&number) {
                continue;
            }
            let mut row = row.clone();
            if group {
                let children: Vec<u64> = row["children"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(Value::as_u64)
                    .filter(|child| *child != number && remaining.remove(child))
                    .collect();
                if children.is_empty() {
                    continue;
                }
                row["children"] = json!(children);
            }
            remaining.remove(&number);
            plan[key].as_array_mut().unwrap().push(row);
        }
    }
    for number in remaining {
        plan["needs_beef"]
            .as_array_mut()
            .unwrap()
            .push(json!({"issue":number,"unclassified":true}));
    }
    if let Some(edges) = output["dependencies"].as_array() {
        plan["dependencies"]
            .as_array_mut()
            .unwrap()
            .extend(edges.iter().cloned());
    }
}

fn flag_collisions(plan: &mut Value, mut scopes: Vec<WorkerScope>) {
    for row in plan["ready"].as_array().into_iter().flatten() {
        let touched_files = extract_touched_files(Some(row), None);
        if !touched_files.is_empty() {
            scopes.push(WorkerScope {
                issue: row["issue"].as_u64(),
                touched_files,
                worktree_path: None,
            });
        }
    }
    for group in plan["group_together"].as_array_mut().into_iter().flatten() {
        let touched_files = extract_touched_files(Some(group), None);
        let collision = has_file_conflict(&touched_files, &scopes);
        if collision.conflict {
            group["deferred"] = json!(true);
            group["fileCollision"] = json!(collision);
        } else {
            scopes.push(WorkerScope {
                issue: group["parent"].as_u64(),
                touched_files,
                worktree_path: None,
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::claims::GhApiError;
    use pdd_infra::github::{GithubRate, GithubReply};
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn fetch_updates_only_the_trusted_remote_tracking_ref() {
        let root = tempfile::tempdir().unwrap();
        let upstream = root.path().join("upstream");
        let checkout = root.path().join("checkout");
        std::fs::create_dir(&upstream).unwrap();
        let env: BTreeMap<String, String> = std::env::vars().collect();
        let git = |cwd: &Path, args: &[&str]| run_git_env(cwd, args, &env).unwrap();
        git(&upstream, &["init", "-b", "main"]);
        git(
            &upstream,
            &[
                "-c",
                "user.name=Tester",
                "-c",
                "user.email=test@example.com",
                "commit",
                "--allow-empty",
                "-m",
                "Initial",
            ],
        );
        git(root.path(), &["clone", "--no-tags", "upstream", "checkout"]);
        let initial = git(&checkout, &["rev-parse", "HEAD"]);
        std::fs::write(checkout.join("unfinished.txt"), "local edit").unwrap();
        git(
            &upstream,
            &[
                "-c",
                "user.name=Tester",
                "-c",
                "user.email=test@example.com",
                "commit",
                "--allow-empty",
                "-m",
                "Remote update",
            ],
        );
        git(&upstream, &["tag", "untouched-tag"]);
        let expected = git(&upstream, &["rev-parse", "HEAD"]);
        let input = AutopilotCommandInput {
            subcommand: "tick",
            args: &[],
            flags: &BTreeMap::new(),
            cwd: &checkout,
            env: &env,
            state_root: None,
            base_ref: Some("main"),
            now_override_ms: None,
            gh: None,
            stage_runner: None,
            pdd_bin: None,
            available_providers: None,
            skip_live_health: true,
        };
        refresh_origin_base(&input).unwrap();
        assert_eq!(
            git(&checkout, &["rev-parse", "refs/remotes/origin/main"]),
            expected
        );
        assert_eq!(git(&checkout, &["rev-parse", "HEAD"]), initial);
        assert!(git(&checkout, &["tag", "--list"]).is_empty());
        assert_eq!(
            std::fs::read_to_string(checkout.join("unfinished.txt")).unwrap(),
            "local edit"
        );
    }

    #[test]
    fn not_modified_reuses_the_page_and_records_304_instead_of_a_counted_read() {
        struct ETags(AtomicUsize);
        impl GhClient for ETags {
            fn rest(&self, _: &str, _: &str, _: Option<&Value>) -> Result<Value, GhApiError> {
                unreachable!("conditional list should use the HTTP envelope")
            }
            fn conditional_page(
                &self,
                path: &str,
                tag: Option<&str>,
            ) -> Result<GithubReply, GhApiError> {
                assert!(path.contains("page=1"));
                let hit = self.0.fetch_add(1, Ordering::SeqCst) > 0;
                assert_eq!(tag, hit.then_some("\"same\""));
                Ok(GithubReply {
                    status: if hit { 304 } else { 200 },
                    etag: Some("\"same\"".into()),
                    link: None,
                    rate: Some(GithubRate {
                        resource: "core".into(),
                        remaining: 4999,
                        limit: Some(5000),
                        reset_at: Some(now_ms() + 3600000),
                    }),
                    body: if hit {
                        String::new()
                    } else {
                        r#"[{"number":5}]"#.into()
                    },
                })
            }
        }
        let state = tempfile::tempdir().unwrap();
        let github = ETags(AtomicUsize::new(0));
        let repo = PinnedRepo {
            owner: "org".into(),
            repo: "repo".into(),
            full_name: "org/repo".into(),
        };
        for _ in 0..3 {
            let issues = open_issues(&github, state.path(), &repo, usize::MAX).unwrap();
            assert_eq!(issues, vec![json!({"number":5})]);
        }
        let ledger = GithubLedger::new(state.path(), &repo.full_name).read();
        assert_eq!(
            ledger
                .iter()
                .filter(|entry| entry.status != Some(304))
                .count(),
            1
        );
        assert_eq!(
            ledger
                .iter()
                .filter(|entry| entry.conditional == Some(true))
                .count(),
            2
        );
        assert!(ledger.iter().all(|entry| entry.remaining == Some(4999)));
    }
}
