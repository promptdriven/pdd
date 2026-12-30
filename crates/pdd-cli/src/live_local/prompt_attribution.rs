// Prompt: prompts/cli/live-local.prompt.md

//! Prompt Space live-local declaration synthesis and per-Story / per-part proof attribution.

use super::manifest::ManifestCommand;
#[cfg(any(unix, test))]
use super::prompt_bridge::BridgeObservation;
#[cfg(any(unix, test))]
use pdd_core::live_local::EvidenceItem;
use pdd_core::live_local::{LiveLocalDeclarations, NeedSpec, ProofClause, ProofLevel, SpawnTarget};
use std::collections::{BTreeMap, BTreeSet};
#[cfg(any(unix, test))]
use std::path::Path;

pub(super) fn resolve_check_command_for_cell(
    verify_cfg: &pdd_core::verify_paths::VerifyConfig,
    clause_id: &str,
    part_id: &str,
    clause_needs: &[String],
) -> Option<String> {
    let checks = verify_cfg.paths();
    let exact_colon = format!("{clause_id}:{part_id}");
    let exact_dash = format!("{clause_id}-{part_id}");
    let exact_under = format!("{clause_id}_{part_id}");

    if let Some(c) = checks
        .iter()
        .find(|r| r.id() == exact_colon || r.id() == exact_dash || r.id() == exact_under)
    {
        return Some(c.run().to_string());
    }
    if let Some(c) = checks.iter().find(|r| {
        r.scope() == Some(part_id) && (r.id() == clause_id || r.tier() == Some("local-live"))
    }) {
        return Some(c.run().to_string());
    }
    if let Some(c) = checks
        .iter()
        .find(|r| r.id() == clause_id || r.id() == part_id || r.scope() == Some(part_id))
    {
        return Some(c.run().to_string());
    }
    if let Some(c) = checks.iter().find(|r| r.tier() == Some("local-live")) {
        return Some(c.run().to_string());
    }
    if !clause_needs.is_empty() {
        if let Some(c) = checks.iter().find(|r| {
            r.needs()
                .iter()
                .any(|n| clause_needs.iter().any(|cn| cn == n))
        }) {
            return Some(c.run().to_string());
        }
    }
    if let Some(cmd) = verify_cfg.test_cmd() {
        return Some(cmd.to_string());
    }
    if clause_id == "live-local" && checks.len() == 1 {
        return Some(checks[0].run().to_string());
    }
    None
}

pub(super) fn synthesize_prompt_runtime_manifest_declarations(
    manifest: &super::manifest::ValidatedCommandManifest,
) -> LiveLocalDeclarations {
    let mut needs = BTreeMap::new();
    let mut need_ids = Vec::new();
    for exe in manifest.prompt_runtime_executables() {
        needs.insert(
            exe.clone(),
            NeedSpec::Tool {
                binary: exe.clone(),
            },
        );
        need_ids.push(exe.clone());
    }
    let parts = vec!["app".to_string()];
    let mut clauses = BTreeMap::new();
    clauses.insert(
        "live-local".to_string(),
        ProofClause::new(parts.clone(), ProofLevel::LiveLocal, need_ids),
    );
    LiveLocalDeclarations::from_parts(needs, parts, clauses)
}

pub(super) fn synthesize_default_clause_for_declared_needs(
    decl: &LiveLocalDeclarations,
    narrowing_manifest: Option<&super::manifest::ValidatedCommandManifest>,
    real_needs: &[String],
) -> LiveLocalDeclarations {
    let parts = if decl.runtime_parts().is_empty() {
        vec!["app".to_string()]
    } else {
        decl.runtime_parts().to_vec()
    };
    let manifest_exes: Option<BTreeSet<String>> = narrowing_manifest
        .filter(|m| m.is_prompt_runtime_manifest())
        .map(|m| m.prompt_runtime_executables().iter().cloned().collect());
    // Exclude manual opt-in `real` needs unless explicitly requested via `--real <need>`,
    // and intersect with an explicit narrowing prompt-runtime `--command-manifest` when supplied.
    let need_ids: Vec<String> = decl
        .needs()
        .iter()
        .filter(|(nid, spec)| {
            !matches!(spec, NeedSpec::Real { .. }) || real_needs.iter().any(|r| r == *nid)
        })
        .filter(|(nid, spec)| match &manifest_exes {
            None => true,
            Some(exes) => {
                if exes.contains(*nid) {
                    return true;
                }
                match spec {
                    NeedSpec::Tool { binary } => exes.contains(binary),
                    NeedSpec::Spawn(SpawnTarget::Image { alias }) => match alias.as_str() {
                        "postgres" => exes.contains("psql"),
                        "redis" => exes.contains("redis-cli"),
                        "mailpit" | "localstack" => exes.contains("curl"),
                        _ => false,
                    },
                    NeedSpec::Spawn(SpawnTarget::Program { .. }) | NeedSpec::TestApi { .. } => {
                        exes.contains("curl")
                    }
                    _ => false,
                }
            }
        })
        .map(|(nid, _)| nid.clone())
        .collect();
    if need_ids.is_empty() {
        return decl.clone();
    }
    let mut clauses = BTreeMap::new();
    clauses.insert(
        "live-local".to_string(),
        ProofClause::new(parts.clone(), ProofLevel::LiveLocal, need_ids),
    );
    LiveLocalDeclarations::from_parts(decl.needs().clone(), parts, clauses)
}

pub(super) fn synthesize_legacy_manifest_declarations(
    commands: &[ManifestCommand],
) -> LiveLocalDeclarations {
    let mut needs = BTreeMap::new();
    let mut parts_set = BTreeSet::new();
    let mut clause_parts: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut clause_needs: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for cmd in commands {
        needs.insert(
            cmd.id().to_string(),
            NeedSpec::Tool {
                binary: cmd.binary().to_string(),
            },
        );
        parts_set.insert(cmd.part().to_string());
        clause_parts
            .entry(cmd.clause().to_string())
            .or_default()
            .insert(cmd.part().to_string());
        clause_needs
            .entry(cmd.clause().to_string())
            .or_default()
            .insert(cmd.id().to_string());
    }

    let mut clauses = BTreeMap::new();
    for (cid, pset) in clause_parts {
        let nvec = clause_needs
            .remove(&cid)
            .map(|s| s.into_iter().collect())
            .unwrap_or_default();
        clauses.insert(
            cid,
            ProofClause::new(pset.into_iter().collect(), ProofLevel::LiveLocal, nvec),
        );
    }
    LiveLocalDeclarations::from_parts(needs, parts_set.into_iter().collect(), clauses)
}

#[cfg(any(unix, test))]
#[derive(Debug, Clone)]
pub(super) struct StoryRunObservation {
    pub(super) story_key: Option<String>,
    pub(super) stem: Option<String>,
    pub(super) rc: i32,
    pub(super) declared_ports: BTreeSet<String>,
    pub(super) obs: BridgeObservation,
}

#[cfg(any(unix, test))]
fn story_matches_identifier(run: &StoryRunObservation, ident: &str) -> bool {
    if run.story_key.as_deref() == Some(ident) {
        return true;
    }
    if run
        .story_key
        .as_deref()
        .is_some_and(|k| k.ends_with(&format!("/{ident}")))
    {
        return true;
    }
    run.stem.as_deref() == Some(ident)
}

#[cfg(any(unix, test))]
fn story_satisfies_clause_live(
    run: &StoryRunObservation,
    clause: &pdd_core::live_local::ProofClause,
) -> bool {
    if run.rc != 0 || run.obs.executed_calls == 0 {
        return false;
    }
    let needs_ok = if clause.needs().is_empty() {
        true
    } else {
        clause
            .needs()
            .iter()
            .all(|n| run.obs.executed_needs.contains(n))
    };
    if !needs_ok {
        return false;
    }
    if run.declared_ports.is_empty() {
        true
    } else {
        run.declared_ports
            .iter()
            .any(|p| run.obs.executed_ports.contains(p))
    }
}

#[cfg(any(unix, test))]
pub(super) fn attribute_prompt_space_live_evidence(
    decl: &LiveLocalDeclarations,
    eligible_live_clauses: &BTreeSet<String>,
    verify_cfg: &pdd_core::verify_paths::VerifyConfig,
    operands: &[String],
    story_runs: &[StoryRunObservation],
) -> Vec<EvidenceItem> {
    // Attribute `Live-local` proof strictly per Story AND per runtime part:
    // 1. Each Story has its own isolated `StoryRunObservation` (captured & reset per Story),
    //    so two Stories declaring the same command (e.g. `git.branch`) NEVER bleed credit.
    // 2. Multi-part clauses (`clause.parts().len() > 1`) strictly enforce `live-local.prompt.md`:
    //    every required part MUST have matching evidence from its OWN part Story (`<clause>-<part>`,
    //    `<clause>_<part>`, or `<part>`); a single Story NEVER covers two distinct runtime parts.
    // 3. Single-part clauses (`clause.parts().len() == 1`) match their own Story (`<clause>`,
    //    `<clause>-<part>`, `<clause>_<part>`, `<part>`), or — when an app-level Story (like
    //    `my-app`) does not collide with any other named clause — match that Story ONLY if its own
    //    live execution actually exercised the clause's required needs and declared ports.
    // 4. Real Story failure (`rc == 1`) records `Failed` (exit 1) for every clause/part owned by
    //    that failing Story, even when failure occurred before reaching a live command.
    let selected_stems: BTreeSet<String> = operands
        .iter()
        .filter_map(|op| {
            let trimmed = op.trim().trim_start_matches("./");
            if trimmed.is_empty() || trimmed == "." {
                return None;
            }
            Path::new(trimmed)
                .file_stem()
                .and_then(|s| s.to_str())
                .map(|s| s.trim_end_matches(".prompt").to_string())
        })
        .collect();
    let has_explicit_selection = !selected_stems.is_empty();
    let single_synthesized_default =
        decl.proof_clauses().len() == 1 && decl.proof_clauses().contains_key("live-local");

    let any_clause_matches_selection = has_explicit_selection
        && eligible_live_clauses.iter().any(|cid| {
            selected_stems.contains(cid)
                || decl.proof_clauses().get(cid).is_some_and(|c| {
                    c.parts().iter().any(|part| {
                        selected_stems.contains(&format!("{cid}-{part}"))
                            || selected_stems.contains(&format!("{cid}_{part}"))
                            || selected_stems.contains(part)
                    })
                })
        });

    // Identify Story runs that directly own a specific named clause or part so they never
    // fall back to crediting an unrelated sibling clause.
    let story_is_owned_by_other_clause =
        |run: &StoryRunObservation, current_clause: &str| -> bool {
            eligible_live_clauses.iter().any(|other_cid| {
                if other_cid == current_clause {
                    return false;
                }
                if story_matches_identifier(run, other_cid) {
                    return true;
                }
                decl.proof_clauses().get(other_cid).is_some_and(|c| {
                    c.parts().iter().any(|p| {
                        story_matches_identifier(run, &format!("{other_cid}-{p}"))
                            || story_matches_identifier(run, &format!("{other_cid}_{p}"))
                    })
                })
            })
        };

    let mut out = Vec::new();
    for clause_id in eligible_live_clauses {
        let Some(clause) = decl.proof_clauses().get(clause_id) else {
            continue;
        };
        if any_clause_matches_selection
            && !single_synthesized_default
            && !selected_stems.contains(clause_id)
        {
            let matches_any_part_stem = clause.parts().iter().any(|part| {
                selected_stems.contains(&format!("{clause_id}-{part}"))
                    || selected_stems.contains(&format!("{clause_id}_{part}"))
                    || selected_stems.contains(part)
            });
            if !matches_any_part_stem {
                continue;
            }
        }

        let multi_part = clause.parts().len() > 1;
        for part_id in clause.parts() {
            if resolve_check_command_for_cell(verify_cfg, clause_id, part_id, clause.needs())
                .is_some()
            {
                continue;
            }
            if any_clause_matches_selection
                && !single_synthesized_default
                && !selected_stems.contains(clause_id)
            {
                let part_selected = selected_stems.contains(&format!("{clause_id}-{part_id}"))
                    || selected_stems.contains(&format!("{clause_id}_{part_id}"))
                    || selected_stems.contains(part_id);
                if !part_selected {
                    continue;
                }
            }

            let allow_bare_part = eligible_live_clauses.len() == 1;
            let matched_runs: Vec<&StoryRunObservation> = if multi_part {
                // Multi-part clause: strictly require a dedicated Story for THIS specific part.
                // A bare `<part>` Story (e.g. `app.md`) is ONLY allowed when there is 1 eligible
                // clause, so `app.md` never falsely credits every clause sharing part `app`!
                story_runs
                    .iter()
                    .filter(|r| {
                        story_matches_identifier(r, &format!("{clause_id}-{part_id}"))
                            || story_matches_identifier(r, &format!("{clause_id}_{part_id}"))
                            || (allow_bare_part && story_matches_identifier(r, part_id))
                    })
                    .collect()
            } else {
                // Single-part clause: prefer dedicated Story for this clause (`<clause>`,
                // `<clause>-<part>`, `<clause>_<part>`); only allow bare `<part>` or an unowned
                // app-level Story when there is a single eligible clause.
                let direct: Vec<&StoryRunObservation> = story_runs
                    .iter()
                    .filter(|r| {
                        story_matches_identifier(r, clause_id)
                            || story_matches_identifier(r, &format!("{clause_id}-{part_id}"))
                            || story_matches_identifier(r, &format!("{clause_id}_{part_id}"))
                            || (allow_bare_part && story_matches_identifier(r, part_id))
                    })
                    .collect();
                if !direct.is_empty() {
                    direct
                } else if eligible_live_clauses.len() == 1 {
                    story_runs
                        .iter()
                        .filter(|r| !story_is_owned_by_other_clause(r, clause_id))
                        .collect()
                } else {
                    Vec::new()
                }
            };

            if matched_runs.is_empty() {
                continue;
            }
            if matched_runs.iter().any(|r| r.rc == 1) {
                out.push(EvidenceItem::failed(clause_id, part_id));
            } else if matched_runs
                .iter()
                .any(|r| story_satisfies_clause_live(r, clause))
            {
                out.push(EvidenceItem::passed(clause_id, part_id));
            } else if single_synthesized_default
                && !multi_part
                && matched_runs.iter().all(|r| r.rc == 0)
            {
                // P1 #11: For a synthesized default `live-local` clause (when `pdd.json` declared
                // `needs` without explicit `proof_clauses`), needs may be exercised across sibling
                // passing Stories in the same run; credit ONLY if every required need executed live.
                let mut combined_needs: BTreeSet<&str> = BTreeSet::new();
                let mut any_live = false;
                for r in &matched_runs {
                    if r.obs.executed_calls > 0
                        && (r.declared_ports.is_empty()
                            || r.declared_ports
                                .iter()
                                .any(|p| r.obs.executed_ports.contains(p)))
                    {
                        any_live = true;
                        for n in &r.obs.executed_needs {
                            combined_needs.insert(n.as_str());
                        }
                    }
                }
                if any_live
                    && clause
                        .needs()
                        .iter()
                        .all(|n| combined_needs.contains(n.as_str()))
                {
                    out.push(EvidenceItem::passed(clause_id, part_id));
                }
            }
        }
    }
    out
}

pub(super) fn extract_calls_used_from_json(raw: &str) -> Option<u64> {
    let val = serde_json::from_str::<serde_json::Value>(raw.trim()).ok()?;
    let read_calls = |obj: &serde_json::Value| -> Option<u64> {
        obj.get("calls")
            .and_then(|v| v.as_u64())
            .or_else(|| obj.get("ai_calls").and_then(|v| v.as_u64()))
            .or_else(|| obj.get("calls_used").and_then(|v| v.as_u64()))
            .or_else(|| obj.get("total_calls").and_then(|v| v.as_u64()))
            .or_else(|| obj.pointer("/usage/calls").and_then(|v| v.as_u64()))
            .or_else(|| obj.pointer("/usage/ai_calls").and_then(|v| v.as_u64()))
            .or_else(|| obj.pointer("/result/calls").and_then(|v| v.as_u64()))
    };
    if let Some(n) = read_calls(&val) {
        return Some(n);
    }
    let rows = val.get("rows").and_then(|v| v.as_array())?;
    if rows.is_empty() {
        return None;
    }
    let mut total = 0u64;
    for row in rows {
        let n = read_calls(row)?;
        total = total.saturating_add(n);
    }
    Some(total)
}

pub(super) fn merge_hosted_check_json(outputs: &[String]) -> Option<serde_json::Value> {
    let parsed: Vec<serde_json::Map<String, serde_json::Value>> = outputs
        .iter()
        .filter_map(|raw| {
            serde_json::from_str::<serde_json::Value>(raw.trim())
                .ok()
                .and_then(|v| v.as_object().cloned())
        })
        .collect();
    if parsed.is_empty() {
        return None;
    }
    if parsed.len() == 1 {
        return Some(serde_json::Value::Object(
            parsed.into_iter().next().unwrap(),
        ));
    }
    let mut merged = parsed[0].clone();
    let mut batch_ids: Vec<serde_json::Value> = Vec::new();
    for map in &parsed {
        if let Some(bid) = map.get("batch_id").filter(|v| !v.is_null()) {
            if !batch_ids.contains(bid) {
                batch_ids.push(bid.clone());
            }
        }
    }
    if let Some(first_bid) = batch_ids.first() {
        merged.insert("batch_id".to_string(), first_bid.clone());
    }
    if batch_ids.len() > 1 {
        merged.insert("batch_ids".to_string(), serde_json::Value::Array(batch_ids));
    }
    for array_key in ["rows", "stories", "warnings", "problems", "files"] {
        let mut combined = Vec::new();
        let mut saw_key = false;
        for map in &parsed {
            if let Some(arr) = map.get(array_key).and_then(|v| v.as_array()) {
                saw_key = true;
                combined.extend(arr.iter().cloned());
            }
        }
        if saw_key {
            merged.insert(array_key.to_string(), serde_json::Value::Array(combined));
        }
    }
    for sum_key in ["calls_used", "total_calls"] {
        let mut total = 0u64;
        let mut saw_key = false;
        for map in &parsed {
            if let Some(n) = map.get(sum_key).and_then(|v| v.as_u64()) {
                saw_key = true;
                total = total.saturating_add(n);
            }
        }
        if saw_key {
            merged.insert(sum_key.to_string(), serde_json::json!(total));
        }
    }
    merged.remove("summary_line");
    Some(serde_json::Value::Object(merged))
}

#[cfg(test)]
mod prompt_space_attribution_tests {
    use super::*;
    use pdd_core::live_local::parse_live_local_declarations;

    #[test]
    fn pure_prompt_space_attribution_isolates_shared_commands_multi_part_and_failures() {
        let decl = parse_live_local_declarations(
            r#"{
                "runtime_parts": ["app", "worker"],
                "needs": {
                    "git": { "kind": "tool", "binary": "git" }
                },
                "proof_clauses": {
                    "story-a": { "parts": ["app"], "level": "Live-local", "needs": ["git"] },
                    "story-b": { "parts": ["app"], "level": "Live-local", "needs": ["git"] },
                    "unmapped": { "parts": ["app"], "level": "Live-local", "needs": ["git"] },
                    "sync": { "parts": ["app", "worker"], "level": "Live-local", "needs": ["git"] }
                }
            }"#,
        );
        assert!(decl.errors().is_empty(), "errors={:?}", decl.errors());
        let eligible: BTreeSet<String> = [
            "story-a".to_string(),
            "story-b".to_string(),
            "unmapped".to_string(),
            "sync".to_string(),
        ]
        .into_iter()
        .collect();
        let empty_verify = pdd_core::verify_paths::VerifyConfig::empty(
            None,
            pdd_core::verify_paths::VerifyLoadStatus::Ok,
        );

        let git_need: BTreeSet<String> = ["git".into()].into_iter().collect();
        let git_branch: BTreeSet<String> = ["git.branch".into()].into_iter().collect();

        // 1. Shared-command isolation: BOTH story-a and story-b declare `git.branch`.
        //    story-a passes with 0 live calls; ONLY story-b actually executes `git.branch`.
        //    story-a MUST stay Not proved, unmapped MUST stay Not proved, ONLY story-b passes!
        let runs = vec![
            StoryRunObservation {
                story_key: Some("user_stories/story-a".into()),
                stem: Some("story-a".into()),
                rc: 0,
                declared_ports: git_branch.clone(),
                obs: BridgeObservation::default(),
            },
            StoryRunObservation {
                story_key: Some("user_stories/story-b".into()),
                stem: Some("story-b".into()),
                rc: 0,
                declared_ports: git_branch.clone(),
                obs: BridgeObservation {
                    executed_calls: 1,
                    executed_needs: git_need.clone(),
                    executed_ports: git_branch.clone(),
                },
            },
            StoryRunObservation {
                story_key: Some("user_stories/sync-app".into()),
                stem: Some("sync-app".into()),
                rc: 0,
                declared_ports: git_branch.clone(),
                obs: BridgeObservation {
                    executed_calls: 1,
                    executed_needs: git_need.clone(),
                    executed_ports: git_branch.clone(),
                },
            },
        ];
        let ev = attribute_prompt_space_live_evidence(&decl, &eligible, &empty_verify, &[], &runs);
        let pairs: Vec<(&str, &str, bool)> = ev
            .iter()
            .map(|e| (e.clause(), e.part(), e.is_passed()))
            .collect();
        assert_eq!(pairs, vec![("story-b", "app", true), ("sync", "app", true)]);

        // 2. Multi-part strictness: ONE Story (`my-app`) MUST NEVER credit BOTH `app` and `worker`!
        let multi_decl = parse_live_local_declarations(
            r#"{
                "runtime_parts": ["app", "worker"],
                "needs": { "git": { "kind": "tool", "binary": "git" } },
                "proof_clauses": {
                    "sync": { "parts": ["app", "worker"], "level": "Live-local", "needs": ["git"] }
                }
            }"#,
        );
        let sync_only: BTreeSet<String> = ["sync".into()].into_iter().collect();
        let single_story_run = vec![StoryRunObservation {
            story_key: Some("user_stories/my-app".into()),
            stem: Some("my-app".into()),
            rc: 0,
            declared_ports: git_branch.clone(),
            obs: BridgeObservation {
                executed_calls: 1,
                executed_needs: git_need.clone(),
                executed_ports: git_branch.clone(),
            },
        }];
        let ev_multi = attribute_prompt_space_live_evidence(
            &multi_decl,
            &sync_only,
            &empty_verify,
            &["my-app".into()],
            &single_story_run,
        );
        assert!(
            ev_multi.is_empty(),
            "single app Story must NEVER credit two distinct runtime parts: {:?}",
            ev_multi
        );

        // 3. Single-part pure Prompt Space (`parts: ["app"]`): default local proof `pdd test my-app`
        //    proves `sync:app` cleanly!
        let single_part_decl = parse_live_local_declarations(
            r#"{
                "runtime_parts": ["app"],
                "needs": { "git": { "kind": "tool", "binary": "git" } },
                "proof_clauses": {
                    "sync": { "parts": ["app"], "level": "Live-local", "needs": ["git"] }
                }
            }"#,
        );
        let ev_single = attribute_prompt_space_live_evidence(
            &single_part_decl,
            &sync_only,
            &empty_verify,
            &["my-app".into()],
            &single_story_run,
        );
        assert_eq!(
            ev_single
                .iter()
                .map(|e| (e.clause(), e.part(), e.is_passed()))
                .collect::<Vec<_>>(),
            vec![("sync", "app", true)]
        );

        // 4. Real Story failure before any live call (`rc == 1`, `executed_calls == 0`) produces
        //    `Failed` (exit 1) for THAT Story's clause instead of silently downgrading to Not proved.
        let fail_runs = vec![
            StoryRunObservation {
                story_key: Some("user_stories/story-a".into()),
                stem: Some("story-a".into()),
                rc: 1,
                declared_ports: git_branch.clone(),
                obs: BridgeObservation::default(),
            },
            StoryRunObservation {
                story_key: Some("user_stories/story-b".into()),
                stem: Some("story-b".into()),
                rc: 0,
                declared_ports: git_branch,
                obs: BridgeObservation {
                    executed_calls: 1,
                    executed_needs: git_need,
                    executed_ports: ["git.branch".into()].into_iter().collect(),
                },
            },
        ];
        let ev_fail =
            attribute_prompt_space_live_evidence(&decl, &eligible, &empty_verify, &[], &fail_runs);
        assert_eq!(
            ev_fail
                .iter()
                .map(|e| (e.clause(), e.part(), e.is_passed()))
                .collect::<Vec<_>>(),
            vec![("story-a", "app", false), ("story-b", "app", true)]
        );

        // 5. P1-2: Explicitly selecting an unrelated app Story (`pdd test my-app`)
        //    when multiple clauses share the same need (`checkout` and `notify`) MUST NOT credit
        //    either unrelated clause!
        let dual_clause_decl = parse_live_local_declarations(
            r#"{
                "runtime_parts": ["app"],
                "needs": { "git": { "kind": "tool", "binary": "git" } },
                "proof_clauses": {
                    "checkout": { "parts": ["app"], "level": "Live-local", "needs": ["git"] },
                    "notify": { "parts": ["app"], "level": "Live-local", "needs": ["git"] }
                }
            }"#,
        );
        let dual_eligible: BTreeSet<String> =
            ["checkout".into(), "notify".into()].into_iter().collect();
        let ev_unrelated = attribute_prompt_space_live_evidence(
            &dual_clause_decl,
            &dual_eligible,
            &empty_verify,
            &["my-app".into()],
            &single_story_run,
        );
        assert!(
            ev_unrelated.is_empty(),
            "unrelated explicit app Story must NEVER blindly credit multiple clauses: {:?}",
            ev_unrelated
        );

        // 6. P1 #4: A Story named after a bare runtime part (`app.md`) MUST NOT credit multiple
        //    clauses (`checkout` and `notify`) that both use part `app`!
        let bare_app_run = vec![StoryRunObservation {
            story_key: Some("user_stories/app".into()),
            stem: Some("app".into()),
            rc: 0,
            declared_ports: ["git.branch".into()].into_iter().collect(),
            obs: BridgeObservation {
                executed_calls: 1,
                executed_needs: ["git".into()].into_iter().collect(),
                executed_ports: ["git.branch".into()].into_iter().collect(),
            },
        }];
        let ev_bare_part = attribute_prompt_space_live_evidence(
            &dual_clause_decl,
            &dual_eligible,
            &empty_verify,
            &[],
            &bare_app_run,
        );
        assert!(
            ev_bare_part.is_empty(),
            "bare part Story `app.md` must NEVER credit multiple clauses: {:?}",
            ev_bare_part
        );
    }

    #[test]
    fn extract_calls_and_merge_handle_nonnumeric_and_missing_usage_honestly() {
        assert_eq!(
            extract_calls_used_from_json(r#"{"calls":"n/a","calls_used":4}"#),
            Some(4)
        );
        assert_eq!(
            extract_calls_used_from_json(r#"{"rows":[{"calls":"bad"},{"usage":{"ai_calls":3}}]}"#),
            None
        );
        assert_eq!(
            extract_calls_used_from_json(r#"{"rows":[{"calls":2},{"usage":{"ai_calls":3}}]}"#),
            Some(5)
        );
        assert_eq!(
            extract_calls_used_from_json(r#"{"ok":true,"rows":[]}"#),
            None
        );
        assert_eq!(extract_calls_used_from_json("not-json"), None);

        let merged = merge_hosted_check_json(&[
            r#"{"batch_id":"b1","ok":true,"summary_line":"1 passed.","rows":[{"test":"a.json"}]}"#
                .into(),
            r#"{"batch_id":"b2","ok":false,"summary_line":"1 failed.","rows":[{"test":"b.json"}]}"#
                .into(),
        ])
        .expect("merged json");
        assert!(merged.get("summary_line").is_none());
        assert_eq!(merged["rows"].as_array().map(|a| a.len()), Some(2));
    }
}
