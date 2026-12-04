// Prompt: prompts/autopilot/rust-local-build.prompt.md

use crate::claims::is_trusted_collaborator;
use crate::ledger::WORKPAD_HEADER;
use crate::run_bundle::RunBundle;
use crate::runner::{
    build_child_env, create_code_worktree, create_issue_worktree, remove_issue_worktree,
    restrict_git_transport, run_git_env, CreatedWorktree,
};
use crate::triage::{list_pages_until, open_issues, Preview, NOTICE_MARKER};
use crate::verify_gate::run_step;
use chrono::{DateTime, Duration, Utc};
use pdd_infra::fs_safe::{
    assert_safe_private_dir, read_safe_utf8, short_hash, write_atomic_private,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub(crate) fn run(
    preview: &Preview<'_>,
    plan: &Value,
    issues: &[Value],
    quarantined: &[Value],
    comments: &BTreeMap<u64, Vec<Value>>,
    previously_notified: &BTreeSet<u64>,
    bundle: &RunBundle,
    capacity: usize,
) -> Result<Vec<Value>, String> {
    let candidates: Vec<_> = ["ready", "group_together", "needs_beef", "conflict"]
        .into_iter()
        .flat_map(|bucket| plan[bucket].as_array().into_iter().flatten())
        .filter(|row| row["deferred"] != true && row["unclassified"] != true)
        .filter_map(|row| {
            let number = row["parent"].as_u64().or_else(|| row["issue"].as_u64())?;
            let issue = issues.iter().find(|row| row["number"] == number)?;
            let safe = quarantined.iter().find(|row| row["number"] == number)?;
            Some((number, row, issue, safe))
        })
        .take(capacity.min(preview.cfg.max_triage_per_tick as usize))
        .collect();
    if candidates.is_empty() {
        return Ok(Vec::new());
    }
    let dir = assert_safe_private_dir(
        &preview
            .state
            .join("local-build")
            .join(short_hash(&preview.repo.full_name.to_ascii_lowercase())),
        true,
        None,
        "Autopilot investigation state",
    )?;
    let is_public = preview
        .gh
        .rest("GET", &format!("repos/{}", preview.repo.full_name), None)
        .ok()
        .and_then(|repo| repo["private"].as_bool())
        != Some(true);
    let mut history = None;
    let mut results = Vec::with_capacity(candidates.len());
    for (number, classification, issue, safe) in candidates {
        // A backlog run has multiple independent stage hand-offs.
        let single;
        let issue_bundle = if issues.len() == 1 {
            bundle
        } else {
            single = RunBundle::create(preview.input.env, &preview.repo.full_name, true)?;
            single.write_json("issue.json", safe)?;
            &single
        };
        let trusted_comments = comments.get(&number).map_or(&[][..], Vec::as_slice);
        let result = Investigation {
            preview,
            bundle: issue_bundle,
            number,
            classification,
            issue,
            safe,
            trusted_comments,
            previously_notified: previously_notified.contains(&number),
            is_public,
        }
        .run(&dir, &mut history)
        .unwrap_or_else(|error| {
            json!({
                "issue":number,"status":"build-failed","runDir":issue_bundle.dir(),
                "error":crate::redaction::redact_outbound(&error, &[])
            })
        });
        issue_bundle.write_json("build.json", &result)?;
        results.push(result);
    }
    Ok(results)
}

#[derive(Default, Deserialize, Serialize)]
struct Checkpoint {
    notified: bool,
    waiting: Option<String>,
    seen_comments: BTreeSet<u64>,
    redesign: Option<bool>,
}

struct Investigation<'a, 'input> {
    preview: &'a Preview<'input>,
    bundle: &'a RunBundle,
    number: u64,
    classification: &'a Value,
    issue: &'a Value,
    safe: &'a Value,
    trusted_comments: &'a [Value],
    previously_notified: bool,
    is_public: bool,
}

impl Investigation<'_, '_> {
    fn run(&self, state: &Path, history: &mut Option<Value>) -> Result<Value, String> {
        let preview = self.preview;
        let cfg = &preview.cfg.local_build;
        let key = format!("{}.json", self.number);
        let mut checkpoint: Checkpoint = read_safe_utf8(state, &key, 1024 * 1024)
            .and_then(|raw| serde_json::from_str(&raw).ok())
            .unwrap_or_default();
        checkpoint.notified |= self.previously_notified;
        let human_replies: Vec<_> = self
            .trusted_comments
            .iter()
            .filter(|row| row.pointer("/user/type").and_then(Value::as_str) == Some("User"))
            .filter_map(|row| {
                let id = row["id"].as_u64()?;
                let body = row["body"].as_str()?.trim();
                (!body.is_empty()
                    && !body.contains(NOTICE_MARKER)
                    && !body.starts_with(WORKPAD_HEADER))
                .then_some((id, body))
            })
            .collect();
        let reply = human_replies.iter().rev().find(|(id, body)| {
            !checkpoint.seen_comments.contains(id)
                && (checkpoint.waiting.as_deref() != Some("appears-twice-ask-human")
                    || redesign_choice(body).is_some())
        });
        if let Some(status) = &checkpoint.waiting {
            if reply.is_none() {
                return Ok(self.status(status));
            }
        }
        if checkpoint.waiting.as_deref() == Some("appears-twice-ask-human") {
            checkpoint.redesign = reply.and_then(|(_, body)| redesign_choice(body));
        }

        let author_trusted = self
            .issue
            .pointer("/user/login")
            .and_then(Value::as_str)
            .is_some_and(|login| {
                is_trusted_collaborator(
                    &preview.repo.owner,
                    &preview.repo.repo,
                    login,
                    &preview.cfg.trusted_users,
                    preview.gh,
                )
                .trusted
            });

        self.would_write(json!({"method":"POST","path":self.issue_path("reactions"),
            "issue":self.number,"content":"eyes"}))?;
        if history.is_none() {
            *history = Some(read_history(preview)?);
        }
        let workspace = Detached::create(preview, self.bundle)?;
        let is_pdd =
            workspace.path.join("pdd.json").is_file() || workspace.path.join("prompts").is_dir();
        let mut payload = history.as_ref().unwrap().clone();
        payload["repo"] = json!(preview.repo.full_name);
        payload["base_branch"] = json!(preview.cfg.base);
        payload["issue"] = self.safe.clone();
        payload["classification"] = self.classification.clone();
        payload["pdd_repo"] = json!(is_pdd);
        payload["appears_twice_action"] = json!(if cfg.auto_redesign {
            "auto_pr"
        } else {
            "ask_human"
        });
        payload["trusted_reply"] =
            json!(checkpoint.waiting.as_ref().and(reply).map(|(_, body)| body));
        payload["redesign_choice"] = json!(checkpoint.redesign);
        payload["deeper_context"] = if self.is_public && !author_trusted {
            Value::Null
        } else {
            json!(cfg.deeper_context)
        };
        let investigation = preview.stage(
            self.bundle,
            &workspace.path,
            "investigate-brief",
            "INVESTIGATE-BRIEF.md",
            &payload,
        )?;
        drop(workspace);
        let brief = investigation["brief_markdown"].as_str().unwrap_or_default();
        self.bundle.write_text("brief.md", brief)?;
        let outcome = investigation["outcome"]
            .as_str()
            .unwrap_or_default()
            .replace('-', "_");
        if outcome == "already_fixed" {
            checkpoint.waiting = None;
            save_checkpoint(state, &key, &checkpoint)?;
            return Ok(self.status("already-fixed"));
        }
        if !matches!(outcome.as_str(), "ready" | "needs_person") {
            return Err("Investigation returned an unknown outcome".into());
        }

        let repeats = investigation["appears_twice"]["occurrences"]
            .as_u64()
            .unwrap_or(1)
            >= 2;
        if repeats && !cfg.auto_redesign && checkpoint.redesign.is_none() {
            return self.pause(
                state,
                &key,
                checkpoint,
                &human_replies,
                "appears-twice-ask-human",
                question(
                    &investigation,
                    "Reply A for a root-cause redesign or B for a targeted patch.",
                ),
            );
        }
        if outcome == "needs_person"
            || (self.is_public && !(author_trusted || !human_replies.is_empty()))
        {
            let fallback = if outcome == "needs_person" {
                "What behavior did you expect, and what short example shows the difference?"
            } else {
                "Can a repository collaborator confirm that this issue should go ahead?"
            };
            return self.pause(
                state,
                &key,
                checkpoint,
                &human_replies,
                "needs-person",
                question(&investigation, fallback),
            );
        }

        checkpoint.waiting = None;
        save_checkpoint(state, &key, &checkpoint)?;
        self.build(
            is_pdd,
            &investigation,
            brief,
            checkpoint.redesign.unwrap_or(repeats && cfg.auto_redesign),
        )
    }

    fn issue_path(&self, resource: &str) -> String {
        format!(
            "repos/{}/issues/{}/{resource}",
            self.preview.repo.full_name, self.number
        )
    }

    fn would_write(&self, event: Value) -> Result<(), String> {
        self.bundle
            .record_would_be_write(event.as_object().cloned().unwrap())
    }

    fn status(&self, status: &str) -> Value {
        json!({"issue":self.number,"status":status,"runDir":self.bundle.dir()})
    }

    fn pause(
        &self,
        dir: &Path,
        key: &str,
        mut checkpoint: Checkpoint,
        replies: &[(u64, &str)],
        status: &str,
        question: &str,
    ) -> Result<Value, String> {
        if !checkpoint.notified {
            let body: String = question
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ")
                .chars()
                .take(500)
                .collect();
            self.would_write(json!({"method":"POST","path":self.issue_path("comments"),
                "issue":self.number,"body":format!("{body}\n\n{NOTICE_MARKER}")}))?;
            checkpoint.notified = true;
        }
        checkpoint.waiting = Some(status.into());
        checkpoint
            .seen_comments
            .extend(replies.iter().map(|(id, _)| *id));
        save_checkpoint(dir, key, &checkpoint)?;
        Ok(self.status(status))
    }

    fn build(
        &self,
        is_pdd: bool,
        investigation: &Value,
        brief: &str,
        redesign: bool,
    ) -> Result<Value, String> {
        let preview = self.preview;
        let cfg = &preview.cfg.local_build;
        let prompt_space = is_pdd
            && investigation["prompt_already_correct"] != true
            && self.classification["prompt_already_correct"] != true;
        let root = preview.worktree_root;
        let original = Working::new(
            preview,
            create_issue_worktree(
                preview.input.cwd,
                self.number,
                &preview.cfg.base,
                Some(root),
                Some(&preview.cfg.hooks),
                false,
                preview.input.env,
            )?,
        );
        let mut batch = vec![self.number];
        if let Some(children) = self.classification["children"].as_array() {
            for child in children.iter().filter_map(Value::as_u64) {
                if child > 0 && !batch.contains(&child) {
                    batch.push(child);
                }
            }
        }
        let mut report = self.status("built-local");
        let mut payload = json!({"repo":preview.repo.full_name,"base_branch":preview.cfg.base,
            "issue":self.safe,"issues":batch,"brief_markdown":brief,"pdd_repo":is_pdd,
            "redesign_mode":redesign,"max_batch_size":cfg.max_batch_size,
            "branch":original.created.branch_name,"base_sha":original.created.base_sha});
        let mut prompt_head = None;
        if prompt_space {
            let output = preview.stage(
                self.bundle,
                original.path(),
                "prompt-space",
                "PROMPT-SPACE.md",
                &payload,
            )?;
            if output["outcome"] != "ready" {
                return Err("Prompt Space did not produce a ready handoff".into());
            }
            batch = select_batch(&batch, &output["batched_issues"], cfg.max_batch_size);
            let head = original.committed_head(&original.created.base_sha)?;
            verify_prompts(preview, self.bundle, original.path())?;
            if original.committed_head(&original.created.base_sha)? != head {
                return Err("Prompt Space checks changed the commit".into());
            }
            report["promptSpace"] = original.branch_info(&original.created.base_sha, &head);
            original.write_diff(self.bundle, "prompt-space.diff", &original.created.base_sha)?;
            if cfg.stop_after_prompts || !cfg.single_branch {
                self.log_branch(&original, &preview.cfg.base, "prompt-space")?;
            }
            if cfg.stop_after_prompts {
                report["status"] = json!("awaiting-prompt-approval");
                return Ok(report);
            }
            prompt_head = Some(head);
        } else {
            batch.truncate(cfg.max_batch_size.unwrap_or(batch.len()));
        }
        let stacked = match &prompt_head {
            Some(head) if !cfg.single_branch => Some(Working::new(
                preview,
                create_code_worktree(
                    preview.input.cwd,
                    self.number,
                    &preview.cfg.base,
                    root,
                    &preview.cfg.hooks,
                    head,
                    preview.input.env,
                )?,
            )),
            _ => None,
        };
        let worktree = stacked.as_ref().unwrap_or(&original);
        let base = prompt_head.as_deref().unwrap_or(&worktree.created.base_sha);
        payload["issues"] = json!(batch);
        payload["branch"] = json!(worktree.created.branch_name);
        payload["base_sha"] = json!(base);
        payload["fast_path"] = if prompt_space {
            Value::Null
        } else if is_pdd {
            json!("k0-pure-code")
        } else {
            json!("non-pdd")
        };
        let output = preview.stage(
            self.bundle,
            worktree.path(),
            "solve",
            "CODE-SPACE.md",
            &payload,
        )?;
        if output["outcome"] != "ready-for-verify" {
            return Err("Code Space did not produce a ready handoff".into());
        }
        let head = worktree.committed_head(base)?;
        worktree.write_diff(self.bundle, "code-space.diff", base)?;
        report["codeSpace"] = worktree.branch_info(base, &head);
        report["issues"] = json!(batch);
        report["fastPath"] = payload["fast_path"].clone();
        report["redesign"] = json!(redesign);
        let pr_base = if stacked.is_some() {
            &original.created.branch_name
        } else {
            &preview.cfg.base
        };
        self.log_branch(worktree, pr_base, "code-space")?;
        write_verify_handoff(self.bundle, &report)?;
        Ok(report)
    }

    fn log_branch(
        &self,
        worktree: &Working<'_, '_>,
        base: &str,
        phase: &str,
    ) -> Result<(), String> {
        self.would_write(json!({"type":"git-push","branch":worktree.created.branch_name,"base":base,"phase":phase}))?;
        self.would_write(
            json!({"type":"open-pr","head":worktree.created.branch_name,"base":base,"phase":phase}),
        )
    }
}

fn save_checkpoint(dir: &Path, key: &str, checkpoint: &Checkpoint) -> Result<(), String> {
    write_atomic_private(
        &dir.join(key),
        &serde_json::to_vec(checkpoint).map_err(|e| e.to_string())?,
        0o700,
        0o600,
    )
}

fn question<'a>(decision: &'a Value, fallback: &'a str) -> &'a str {
    decision["bounce_back_comment"]
        .as_str()
        .filter(|text| !text.trim().is_empty())
        .unwrap_or(fallback)
}

fn redesign_choice(body: &str) -> Option<bool> {
    let choice = body
        .split_once(':')
        .map_or(body, |(choice, _)| choice)
        .trim();
    match choice {
        "A" | "a" => Some(true),
        "B" | "b" => Some(false),
        _ => None,
    }
}

fn select_batch(candidates: &[u64], selected: &Value, cap: Option<usize>) -> Vec<u64> {
    let selected: BTreeSet<_> = selected
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_u64)
        .collect();
    candidates
        .iter()
        .copied()
        .enumerate()
        .filter(|(index, number)| *index == 0 || selected.contains(number))
        .take(cap.unwrap_or(candidates.len()))
        .map(|(_, number)| number)
        .collect()
}

fn read_history(preview: &Preview<'_>) -> Result<Value, String> {
    let now = preview
        .input
        .now_override_ms
        .and_then(DateTime::from_timestamp_millis)
        .unwrap_or_else(Utc::now);
    let cutoff = now - Duration::days(preview.cfg.local_build.history_days.unwrap_or(120));
    let repo = preview.repo;
    let state = preview.state;
    let gh = preview.gh;
    let history = |resource, suffix: &str, date: &str| -> Result<Vec<Value>, String> {
        Ok(
            list_pages_until(gh, state, repo, resource, suffix, usize::MAX, Some(cutoff))?
                .into_iter()
                .filter(|row| resource != "issues" || row.get("pull_request").is_none())
                .filter(|row| {
                    row[date]
                        .as_str()
                        .and_then(|date| DateTime::parse_from_rfc3339(date).ok())
                        .is_some_and(|date| date >= cutoff)
                })
                .map(|row| json!({"number":row["number"],"title":row["title"],"date":row[date]}))
                .collect(),
        )
    };
    let tree = format!("refs/remotes/origin/{}", preview.cfg.base);
    let paths = run_git_env(
        preview.input.cwd,
        &["ls-tree", "-r", "--name-only", &tree],
        preview.input.env,
    )?;
    let recent_commits = crate::cli_helpers::list_recent_commits(
        preview.input.cwd,
        &preview.cfg.base,
        preview.input.env,
    );
    let opens: Vec<_> = open_issues(gh, state, repo, usize::MAX)?
        .into_iter()
        .map(|row| json!({"number":row["number"],"title":row["title"]}))
        .collect();
    Ok(json!({
        "repo_files":paths.lines().take(400).collect::<Vec<_>>(),
        "recent_commits":recent_commits.into_iter().take(25).collect::<Vec<_>>(),
        "open_issues_summary":opens,
        "closed_issues_history":history("issues", &format!("state=closed&sort=updated&direction=desc&since={}&",
            cutoff.format("%Y-%m-%dT%H%%3A%M%%3A%SZ")), "closed_at")?,
        "merged_prs_history":history("pulls", "state=closed&sort=updated&direction=desc&", "merged_at")?,
    }))
}

struct Detached<'a, 'input> {
    preview: &'a Preview<'input>,
    path: PathBuf,
}

impl<'a, 'input> Detached<'a, 'input> {
    fn create(preview: &'a Preview<'input>, bundle: &RunBundle) -> Result<Self, String> {
        let root =
            assert_safe_private_dir(preview.worktree_root, true, None, "Autopilot worktree")?;
        let path = root.join(format!(
            "issue-investigate-{}",
            bundle.dir().file_name().unwrap().to_string_lossy()
        ));
        run_git_env(
            preview.input.cwd,
            &[
                "-c",
                "core.hooksPath=/dev/null",
                "worktree",
                "add",
                "--detach",
                path.to_str().ok_or("Non-UTF-8 investigation path")?,
                &format!("refs/remotes/origin/{}", preview.cfg.base),
            ],
            preview.input.env,
        )?;
        Ok(Self { preview, path })
    }
}

impl Drop for Detached<'_, '_> {
    fn drop(&mut self) {
        let _ = remove_issue_worktree(
            self.preview.input.cwd,
            &self.path,
            Some(self.preview.worktree_root),
            None,
            self.preview.input.env,
        );
    }
}

struct Working<'a, 'input> {
    preview: &'a Preview<'input>,
    created: CreatedWorktree,
}

impl<'a, 'input> Working<'a, 'input> {
    fn new(preview: &'a Preview<'input>, created: CreatedWorktree) -> Self {
        Self { preview, created }
    }

    fn path(&self) -> &Path {
        &self.created.worktree_path
    }

    fn git(&self, args: &[&str]) -> Result<String, String> {
        run_git_env(self.path(), args, self.preview.input.env)
    }

    fn committed_head(&self, base: &str) -> Result<String, String> {
        let head = self
            .git(&["rev-parse", "--verify", "HEAD"])?
            .trim()
            .to_owned();
        if head == base
            || self.git(&["symbolic-ref", "--short", "HEAD"])?.trim() != self.created.branch_name
            || !self.git(&["status", "--porcelain"])?.is_empty()
        {
            return Err("Build must leave a clean commit on the assigned branch".into());
        }
        self.git(&["merge-base", "--is-ancestor", base, &head])?;
        Ok(head)
    }

    fn branch_info(&self, base: &str, head: &str) -> Value {
        json!({"branch":self.created.branch_name,"head":head,"base":base})
    }

    fn write_diff(&self, bundle: &RunBundle, file: &str, base: &str) -> Result<(), String> {
        bundle.write_text(file, &self.git(&["diff", "--no-ext-diff", base, "HEAD"])?)
    }
}

impl Drop for Working<'_, '_> {
    fn drop(&mut self) {
        let _ = remove_issue_worktree(
            self.preview.input.cwd,
            self.path(),
            Some(self.preview.worktree_root),
            Some(&self.preview.cfg.hooks),
            self.preview.input.env,
        );
    }
}

fn verify_prompts(preview: &Preview<'_>, bundle: &RunBundle, path: &Path) -> Result<(), String> {
    let mut env = build_child_env(preview.input.env, None, None);
    restrict_git_transport(&mut env, false);
    let pdd = preview
        .input
        .pdd_bin
        .and_then(Path::to_str)
        .unwrap_or("pdd");
    let base = format!("origin/{}", preview.cfg.base);
    let timeout = preview.cfg.timeout_minutes as u64 * 60_000;
    let mut checks = Vec::new();
    for args in [
        vec!["lint".into(), "--diff".into(), base],
        vec!["test".into(), "--affected".into()],
    ] {
        if args[0] == "test" {
            env.remove("GH_CONFIG_DIR");
            if let Some(config) = preview.input.env.get("GH_CONFIG_DIR") {
                env.insert("GH_CONFIG_DIR".into(), config.clone());
            }
        }
        let (check, _) = run_step(&args[0], pdd, &args, path, &env, timeout);
        let passed = check.passed;
        checks.push(check);
        bundle.write_json("prompt-space-checks.json", &json!(checks))?;
        if !passed {
            return Err(format!(
                "Prompt Space {} failed. See {}",
                args[0],
                bundle.dir().display()
            ));
        }
    }
    Ok(())
}

fn write_verify_handoff(bundle: &RunBundle, report: &Value) -> Result<(), String> {
    bundle.write_json(
        "verify-handoff.json",
        &json!({"status":"pending","build":report}),
    )
}
