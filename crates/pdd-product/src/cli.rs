use crate::documents::{ProductModel, ProductRun, ProductWave};
use crate::tracker::github_state::{ProductPorts, StartRunRequest};
use crate::tracker::pr_matching::{
    canonical_github_url, product_marker, valid_base, valid_through,
};
use crate::tracker::{
    bind_run_issue, collect_safe_prompt_files, compute_counts, compute_progress,
    load_product_documents, product_warnings, read_product, read_product_doc, rules_for_run,
    trim_folder_slashes, StoryCounts, MISSING_PRODUCT_MAP_MESSAGE,
};
use pdd_infra::redact::cause_text;
use pdd_lint::plan_audit::audit_product_plan;
use pdd_setup::mcp::{load_agent_definitions, AgentDefinition};
use serde::Serialize;
use std::collections::{BTreeMap, HashSet};
use std::path::Path;

const ARCHITECTURE_DOC: &str = "product/architecture.md";
const BUILTIN_AGENTS: &[&str] = &["codex", "claude", "gemini", "agy"];
const AGENT_CHOICES: &str = "--agent codex, --agent claude, --agent gemini or --agent agy";
const SHELL_RESERVED_NAMES: &[&str] = &[
    "BASHOPTS",
    "BASHPID",
    "BASH_ALIASES",
    "BASH_ARGC",
    "BASH_ARGV",
    "BASH_CMDS",
    "BASH_COMMAND",
    "BASH_LINENO",
    "BASH_SOURCE",
    "BASH_SUBSHELL",
    "BASH_VERSINFO",
    "DIRSTACK",
    "EGID",
    "EPOCHREALTIME",
    "EPOCHSECONDS",
    "EUID",
    "FUNCNAME",
    "GID",
    "GROUPS",
    "HISTCMD",
    "KSH_VERSION",
    "LINENO",
    "OPTIND",
    "PIPESTATUS",
    "PPID",
    "RANDOM",
    "SECONDS",
    "SHELLOPTS",
    "SHLVL",
    "SRANDOM",
    "TTYIDLE",
    "UID",
    "ZSH_EVAL_CONTEXT",
    "ZSH_SUBSHELL",
    "_",
    "signals",
];

#[derive(Debug, Clone)]
pub struct AgentValidation {
    pub ok: bool,
    pub agent: Option<String>,
    pub definition: Option<AgentDefinition>,
    pub message: Option<String>,
}

pub fn validate_product_agent(
    requested: Option<&str>,
    env: &BTreeMap<String, String>,
) -> AgentValidation {
    let Some(req) = requested else {
        return AgentValidation {
            ok: true,
            agent: None,
            definition: None,
            message: None,
        };
    };
    if BUILTIN_AGENTS.contains(&req) {
        return AgentValidation {
            ok: true,
            agent: Some(req.to_string()),
            definition: None,
            message: None,
        };
    }
    let definitions = match load_agent_definitions(env) {
        Ok(d) => d,
        Err(err) => {
            return AgentValidation {
                ok: false,
                agent: None,
                definition: None,
                message: Some(format!(
                    "{err} Fix ~/.config/pdd/agents.json, or choose {AGENT_CHOICES}."
                )),
            };
        }
    };
    if let Some(found) = definitions.iter().find(|d| d.name == req) {
        if BUILTIN_AGENTS.contains(&found.id.as_str()) {
            return AgentValidation {
                ok: true,
                agent: Some(found.kind.clone()),
                definition: None,
                message: None,
            };
        }
        let reserved: Vec<&str> = found
            .env
            .keys()
            .filter(|k| SHELL_RESERVED_NAMES.contains(&k.as_str()))
            .map(String::as_str)
            .collect();
        if !reserved.is_empty() {
            return AgentValidation {
                ok: false,
                agent: None,
                definition: None,
                message: Some(format!(
                    "The agents.json entry {} sets names in env that the shell controls: {}. pdd cannot give them to the chat. Remove them from that entry's env, then run the command again.",
                    serde_json::to_string(&found.name).unwrap_or_else(|_| found.name.clone()),
                    reserved.join(", ")
                )),
            };
        }
        return AgentValidation {
            ok: true,
            agent: Some(found.kind.clone()),
            definition: Some(found.clone()),
            message: None,
        };
    }
    let names: Vec<String> = definitions
        .iter()
        .filter(|d| !BUILTIN_AGENTS.contains(&d.id.as_str()))
        .map(|d| serde_json::to_string(&d.name).unwrap_or_else(|_| d.name.clone()))
        .collect();
    let suffix = if names.is_empty() {
        ". ~/.config/pdd/agents.json has no agent with that name.".to_string()
    } else {
        format!(
            ", or a name from ~/.config/pdd/agents.json: {}.",
            names.join(", ")
        )
    };
    AgentValidation {
        ok: false,
        agent: None,
        definition: None,
        message: Some(format!(
            "Unknown agent {}. Choose {AGENT_CHOICES}{suffix}",
            serde_json::to_string(req).unwrap_or_else(|_| req.to_string())
        )),
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct ProductPartCounts {
    pub part: String,
    #[serde(flatten)]
    pub counts: StoryCounts,
}

#[derive(Debug, Clone, Serialize)]
pub struct ProductSliceCounts {
    pub slice: String,
    #[serde(flatten)]
    pub counts: StoryCounts,
}

#[derive(Debug, Clone, Serialize)]
pub struct ProductRunStatus {
    pub run: String,
    pub issue: Option<u64>,
    pub state: String,
    pub prs: Vec<u64>,
    #[serde(rename = "fromPr")]
    pub from_pr: Option<u64>,
    #[serde(rename = "sharedSurfaces", skip_serializing_if = "Vec::is_empty")]
    pub shared_surfaces: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ProductStatusReport {
    pub name: String,
    pub size: String,
    pub parts: Vec<ProductPartCounts>,
    pub slices: Vec<ProductSliceCounts>,
    pub waves: Vec<ProductWave>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub base: Option<String>,
    #[serde(rename = "baseSha", skip_serializing_if = "Option::is_none")]
    pub base_sha: Option<String>,
    pub runs: Vec<ProductRunStatus>,
    pub ready: Vec<String>,
    pub questions: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<String>,
    #[serde(skip)]
    pub comparison_bases: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ProductWaitingRun {
    pub run: String,
    pub needs: Vec<String>,
    #[serde(rename = "sharedSurfaces", skip_serializing_if = "Vec::is_empty")]
    pub shared_surfaces: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ProductNextReport {
    pub ready: Vec<String>,
    pub waiting: Vec<ProductWaitingRun>,
    pub waves: Vec<ProductWave>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub base: Option<String>,
    #[serde(rename = "baseSha", skip_serializing_if = "Option::is_none")]
    pub base_sha: Option<String>,
    pub guidance: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct ProductCommandInput<'a> {
    pub command: &'a str,
    pub run: Option<&'a str>,
    pub no_run: bool,
    pub agent: &'a str,
    pub through: Option<&'a str>,
    pub base: Option<&'a str>,
    pub json: bool,
    pub cwd: &'a Path,
}

#[derive(Debug, Clone)]
pub struct ProductCommandResult {
    pub exit_code: i32,
    pub message: String,
    pub issue: Option<u64>,
    pub created: bool,
    pub started: bool,
    pub handoff: Option<String>,
}

pub fn product_status(
    cwd: &Path,
    through: Option<&str>,
    base: Option<&str>,
    ports: &dyn ProductPorts,
) -> Result<ProductStatusReport, String> {
    let prog = compute_progress(cwd, through, base, None, ports)?;
    let mut all_warnings = prog.warnings.clone();
    if !ports.uses_custom_reader()
        && !prog.plan_text.is_empty()
        && (!prog.docs.prompts.is_empty() || !prog.docs.boundary_operations.is_empty())
    {
        let mut tracked_folders: Vec<String> = prog
            .docs
            .product
            .parts
            .iter()
            .map(|p| trim_folder_slashes(&p.folder))
            .filter(|s| !s.is_empty())
            .collect();
        for item in &prog.docs.prompts {
            if let Some((dir, _)) = item.path().rsplit_once('/') {
                if !dir.is_empty() {
                    tracked_folders.push(dir.to_string());
                }
            }
        }
        if let Some(prompt_files) = collect_safe_prompt_files(cwd, &tracked_folders) {
            let audit = audit_product_plan(&prog.map_text, &prog.plan_text, &prompt_files);
            for msg in audit.warnings() {
                if !all_warnings.contains(msg) {
                    all_warnings.push(msg.clone());
                }
            }
        }
    }

    let product = &prog.docs.product;
    let core: Vec<_> = product
        .stories
        .iter()
        .filter(|s| {
            s.tag == "CORE"
                && product
                    .runs
                    .iter()
                    .any(|r| r.stories.iter().any(|id| id == &s.id))
        })
        .collect();

    let mut parts: Vec<ProductPartCounts> = product
        .parts
        .iter()
        .map(|part| {
            let ids: Vec<String> = core
                .iter()
                .filter(|s| s.part == part.part)
                .map(|s| s.id.clone())
                .collect();
            ProductPartCounts {
                part: part.part.clone(),
                counts: compute_counts(&ids, &prog.details),
            }
        })
        .collect();

    let journey_ids: Vec<String> = product
        .runs
        .iter()
        .filter(|r| r.part == "all")
        .flat_map(|r| r.stories.iter())
        .filter(|id| product.journeys.iter().any(|j| &j.id == *id))
        .cloned()
        .collect();
    if !journey_ids.is_empty() {
        parts.push(ProductPartCounts {
            part: "journeys".to_string(),
            counts: compute_counts(&journey_ids, &prog.details),
        });
    }

    let mut slice_names = Vec::new();
    let mut seen_slice = HashSet::new();
    for r in &product.runs {
        if seen_slice.insert(r.slice.clone()) {
            slice_names.push(r.slice.clone());
        }
    }
    let slices: Vec<ProductSliceCounts> = slice_names
        .into_iter()
        .map(|slice| {
            let ids: Vec<String> = product
                .runs
                .iter()
                .filter(|r| r.slice == slice)
                .flat_map(|r| r.stories.iter())
                .filter(|id| {
                    journey_ids.iter().any(|j| j == *id) || core.iter().any(|s| &s.id == *id)
                })
                .cloned()
                .collect();
            ProductSliceCounts {
                slice,
                counts: compute_counts(&ids, &prog.details),
            }
        })
        .collect();

    let runs: Vec<ProductRunStatus> = prog
        .details
        .iter()
        .map(|detail| {
            let pr_summary = detail
                .prs
                .iter()
                .map(|pr| {
                    let st = if pr.is_draft {
                        "draft".to_string()
                    } else {
                        pr.state.to_ascii_lowercase()
                    };
                    format!("PR #{} ({st})", pr.number)
                })
                .collect::<Vec<_>>()
                .join(", ");
            let has_merged_display = detail.prs.iter().any(|pr| pr.state == "MERGED");
            let state = if detail.unverified {
                "unverified".to_string()
            } else if detail.done {
                "merged".to_string()
            } else if detail.closed_unbuilt {
                format!(
                    "issue closed ({} of {} pass)",
                    detail.story_counts.pass, detail.story_counts.total
                )
            } else if let Some(ref loc) = detail.local {
                match loc.stage_id.as_deref() {
                    Some(id) if !id.is_empty() => format!("{} (step: {id})", loc.state),
                    _ => loc.state.clone(),
                }
            } else if has_merged_display || !detail.prs.is_empty() {
                pr_summary
            } else if detail.issue.is_some() {
                "issue ready".to_string()
            } else {
                "planned".to_string()
            };
            ProductRunStatus {
                run: detail.run.run.clone(),
                issue: detail.issue.as_ref().map(|i| i.number),
                state,
                prs: detail.prs.iter().map(|p| p.number).collect(),
                from_pr: detail.from_pr,
                shared_surfaces: detail.run.shared_surfaces.clone(),
            }
        })
        .collect();

    Ok(ProductStatusReport {
        name: product.name.clone(),
        size: product.size.clone(),
        parts,
        slices,
        waves: prog.waves,
        base: (!prog.base_branch.is_empty()).then_some(prog.base_branch),
        base_sha: prog.base_sha,
        runs,
        ready: prog.ready,
        questions: product.questions.clone(),
        warnings: all_warnings,
        comparison_bases: prog.bases,
    })
}

pub fn product_next(
    cwd: &Path,
    through: Option<&str>,
    base: Option<&str>,
    ports: &dyn ProductPorts,
) -> Result<ProductNextReport, String> {
    let prog = compute_progress(cwd, through, base, None, ports)?;
    let waiting: Vec<ProductWaitingRun> = prog
        .details
        .iter()
        .filter(|d| !d.unverified && (d.issue.is_none() || d.closed_unbuilt))
        .filter_map(|d| {
            let needs = prog.needs_for(&d.run);
            (!needs.is_empty()).then(|| ProductWaitingRun {
                run: d.run.run.clone(),
                needs,
                shared_surfaces: d.run.shared_surfaces.clone(),
            })
        })
        .collect();
    let guidance = if prog.docs.product.size == "small" {
        "run one feature run".to_string()
    } else if prog.ready.len() >= 2 {
        "These can run in parallel, or one person can start them in order.".to_string()
    } else {
        String::new()
    };
    Ok(ProductNextReport {
        ready: prog.ready,
        waiting,
        waves: prog.waves,
        base: (!prog.base_branch.is_empty()).then_some(prog.base_branch),
        base_sha: prog.base_sha,
        guidance,
        warnings: prog.warnings,
    })
}

fn issue_title(product: &ProductModel, run: &ProductRun, warnings: &mut Vec<String>) -> String {
    let full = format!("{}: {} ({})", product.name, run.run, run.stories.join(", "));
    if full.chars().count() <= 256 {
        return full;
    }
    warnings.push(format!(
        "Warning: {}'s issue title was shortened; all {} Stories remain in its body.",
        run.run,
        run.stories.len()
    ));
    let suffix = format!(" ({} Stories)", run.stories.len());
    let label: Vec<char> = format!("{}: {}", product.name, run.run).chars().collect();
    let room = 256usize.saturating_sub(suffix.chars().count());
    let head: String = if label.len() > room {
        let mut s: String = label[..room.saturating_sub(1)].iter().collect();
        s.push('…');
        s
    } else {
        label.into_iter().collect()
    };
    format!("{head}{suffix}")
}

pub fn product_start(
    input: &ProductCommandInput<'_>,
    ports: &dyn ProductPorts,
) -> ProductCommandResult {
    let mut issue_num: Option<u64> = None;
    let mut created = false;
    let step = (|| -> Result<ProductCommandResult, String> {
        let explicit_through = valid_through(input.through)?;
        let explicit_base = valid_base(input.base)?;
        let run_name = input
            .run
            .filter(|s| !s.is_empty())
            .ok_or_else(|| "Unknown planned run .".to_string())?;
        let (docs, _, _) = load_product_documents(input.cwd, ports)?;
        let planned = docs
            .product
            .runs
            .iter()
            .find(|r| r.run == run_name)
            .cloned()
            .ok_or_else(|| format!("Unknown planned run {run_name}."))?;
        let env = ports.env();
        let chosen = validate_product_agent(Some(input.agent), &env);
        if !chosen.ok {
            return Err(chosen
                .message
                .unwrap_or_else(|| "Invalid agent.".to_string()));
        }
        let effective_through = explicit_through.clone().or_else(|| {
            (docs.product.through.as_deref() == Some("prompt-pr")).then(|| "prompt-pr".to_string())
        });
        let mut state = compute_progress(
            input.cwd,
            explicit_through.as_deref(),
            explicit_base.as_deref(),
            Some(run_name),
            ports,
        )?;
        let selected = state
            .details
            .iter()
            .find(|d| d.run.run == run_name)
            .cloned()
            .ok_or_else(|| format!("Unknown planned run {run_name}."))?;
        issue_num = selected.issue.as_ref().map(|i| i.number);
        if selected.unverified {
            return Err(format!(
                "Saved issue #{} for {run_name} is unverified: {}. Run pdd product start {run_name} to link it again.",
                issue_num.unwrap_or(0),
                selected.reason.as_deref().unwrap_or("unknown reason")
            ));
        }

        let parent = state
            .local_runs
            .iter()
            .find(|r| r.workflow.as_deref() == Some("product"));
        let parent_issue_number = parent.map(|p| p.number).or(docs.product.issue);

        if issue_num.is_none() {
            let mut active_parts = vec![planned.part.clone()];
            active_parts.extend(planned.shared_surfaces.iter().cloned());
            let mut contract_files = Vec::new();
            if docs.product.size != "small" {
                let mut seen_c = HashSet::new();
                for row in &docs.boundaries {
                    if (planned.part == "all"
                        || active_parts.iter().any(|p| p == &row.from || p == &row.to))
                        && seen_c.insert(row.contract.clone())
                    {
                        contract_files.push(row.contract.clone());
                    }
                }
                if seen_c.insert("contracts/world.md".to_string()) {
                    contract_files.push("contracts/world.md".to_string());
                }
            }
            let shared_surface_desc: Vec<String> = planned
                .shared_surfaces
                .iter()
                .map(|surface| {
                    let part_info = docs.product.parts.iter().find(|p| &p.part == surface);
                    let surface_prompts: Vec<&str> = docs
                        .product
                        .prompts
                        .iter()
                        .filter(|p| &p.part == surface)
                        .map(|p| p.path.as_str())
                        .collect();
                    let label = match part_info {
                        Some(pi) if !pi.folder.is_empty() => format!("{surface} ({})", pi.folder),
                        _ => surface.clone(),
                    };
                    if surface_prompts.is_empty() {
                        label
                    } else {
                        format!("{label} [{}]", surface_prompts.join(", "))
                    }
                })
                .collect();
            let matching_rules = rules_for_run(&docs.product, &planned);
            let mut rules_block = Vec::new();
            if !matching_rules.is_empty() {
                rules_block.push(String::new());
                rules_block.push("## Rules to check".to_string());
                for entry in matching_rules {
                    let verified = if entry.verified_by.is_empty() {
                        String::new()
                    } else {
                        format!(" (Verified by: {})", entry.verified_by)
                    };
                    if !entry.id.is_empty() {
                        rules_block.push(format!(
                            "- {} ({}): {}{verified}",
                            entry.id, entry.owner, entry.rule
                        ));
                    } else {
                        rules_block.push(format!("- {}{verified}", entry.rule));
                    }
                }
            }
            let integration_guidance = if planned.part == "all" {
                format!(
                    "Integration run across all parts: verify real unmocked cross-part journeys (no fake parts) and run `pdd --product`.{}",
                    if contract_files.is_empty() {
                        ""
                    } else {
                        " Do not change contracts/ in this run."
                    }
                )
            } else if !contract_files.is_empty() {
                "Other parts are fakes from their contracts. Do not change contracts/ in this run."
                    .to_string()
            } else {
                String::new()
            };

            let mut body_lines: Vec<String> = Vec::new();
            if let Some(pin) = parent_issue_number {
                body_lines.push(format!("Part of #{pin} (product)."));
            }
            body_lines.push(format!(
                "Plan: product/{}.md, run {run_name}, slice {}.",
                if docs.product.size == "small" {
                    "map"
                } else {
                    "plan"
                },
                planned.slice
            ));
            body_lines.push(format!("Stories: {}.", planned.stories.join(", ")));
            let example_part = planned
                .stories
                .first()
                .map(|s| format!(", for example {s}-story.md"))
                .unwrap_or_default();
            body_lines.push(format!(
                "Name each Story file with its map id first{example_part}."
            ));
            for id in &planned.stories {
                let desc = docs
                    .product
                    .stories
                    .iter()
                    .find(|s| &s.id == id)
                    .map(|s| s.story.as_str())
                    .or_else(|| {
                        docs.product
                            .journeys
                            .iter()
                            .find(|j| &j.id == id)
                            .map(|j| j.journey.as_str())
                    })
                    .unwrap_or("");
                body_lines.push(format!("{id}: {desc}"));
            }
            let folder = docs
                .product
                .parts
                .iter()
                .find(|p| p.part == planned.part)
                .map(|p| p.folder.as_str())
                .unwrap_or("user_stories/journeys");
            let contracts_part = if contract_files.is_empty() {
                String::new()
            } else {
                format!(" Contracts: {}.", contract_files.join(", "))
            };
            body_lines.push(format!("Folder: {folder}.{contracts_part}"));
            if !shared_surface_desc.is_empty() {
                body_lines.push(format!(
                    "Shared surfaces to update: {}.",
                    shared_surface_desc.join(", ")
                ));
            }
            if read_product_doc(input.cwd, ARCHITECTURE_DOC, ports).is_ok() {
                body_lines.push(format!("Architecture: {ARCHITECTURE_DOC}."));
            }
            if !integration_guidance.is_empty() {
                body_lines.push(integration_guidance);
            }
            body_lines.extend(rules_block);
            body_lines.push(product_marker(run_name));
            let body = body_lines.join("\n");

            let title = issue_title(&docs.product, &planned, &mut state.warnings);
            let url = ports.create_issue(input.cwd, &state.repo.repository, &title, &body)?;
            let created_num =
                canonical_github_url(url.trim(), &state.repo.repository, "issues", None);
            if created_num == 0 {
                return Err(
                    "Issue creation was not confirmed. Inspect GitHub before trying again."
                        .to_string(),
                );
            }
            issue_num = Some(created_num);
            created = true;
            bind_run_issue(
                ports,
                input.cwd,
                &state.repo.repository,
                run_name,
                created_num,
                &mut state.warnings,
            )?;
        } else if selected.closed_unbuilt {
            if let Some(num) = issue_num {
                ports.reopen_issue(input.cwd, &state.repo.repository, num)?;
            }
        }

        let final_num = issue_num.unwrap_or(0);
        let mut warn_lines = state.warnings.clone();
        let run_prefix = format!("Warning: {run_name} ");
        for w in product_warnings(&docs.product) {
            if w.starts_with(&run_prefix) {
                warn_lines.push(w);
            }
        }
        let still_needs = state.needs_for(&planned);
        if !still_needs.is_empty() {
            warn_lines.push(format!(
                "Advice: {run_name} still needs {}.",
                still_needs.join(", ")
            ));
        }
        let warning_str = warn_lines.join("\n");

        if input.no_run {
            let mut msg_parts = Vec::new();
            if !warning_str.is_empty() {
                msg_parts.push(warning_str);
            }
            msg_parts.push(format!("Issue #{final_num} ready for {run_name}."));
            return Ok(ProductCommandResult {
                exit_code: 0,
                message: msg_parts.join("\n"),
                issue: Some(final_num),
                created,
                started: false,
                handoff: None,
            });
        }

        if let Some(reply_res) = ports.start_run(&StartRunRequest {
            issue: final_num,
            agent: input.agent,
            cwd: input.cwd,
            through: effective_through.as_deref(),
            base: explicit_base.as_deref(),
        }) {
            let reply = reply_res?;
            let mut msg_parts = Vec::new();
            if !warning_str.is_empty() {
                msg_parts.push(warning_str);
            }
            if !reply.message.is_empty() {
                msg_parts.push(reply.message);
            }
            return Ok(ProductCommandResult {
                exit_code: reply.exit_code,
                message: msg_parts.join("\n"),
                issue: Some(final_num),
                created,
                started: reply.exit_code == 0,
                handoff: None,
            });
        }

        let wave_entry = state
            .waves
            .iter()
            .find(|w| w.runs.iter().any(|r| r == run_name));
        let mut meta_parts = Vec::new();
        if let Some(w) = wave_entry {
            meta_parts.push(format!("Wave {}", w.wave));
        }
        if !state.base_branch.is_empty() {
            let sha_part = state
                .base_sha
                .as_deref()
                .map(|s| format!(" @ {}", &s[..s.len().min(7)]))
                .unwrap_or_default();
            meta_parts.push(format!("base {}{sha_part}", state.base_branch));
        }
        let meta = if meta_parts.is_empty() {
            String::new()
        } else {
            format!(" ({})", meta_parts.join(", "))
        };

        let mut handoff_lines = Vec::new();
        if !warning_str.is_empty() {
            handoff_lines.push(warning_str);
        }
        handoff_lines.push(format!("Issue #{final_num} ready for {run_name}{meta}."));
        handoff_lines.push(format!(
            "Next: open your coding agent and run /pdd for issue #{final_num} (or queue it with pdd autopilot tick --issue {final_num})."
        ));
        Ok(ProductCommandResult {
            exit_code: 0,
            message: handoff_lines.join("\n"),
            issue: Some(final_num),
            created,
            started: false,
            handoff: Some("/pdd".to_string()),
        })
    })();

    match step {
        Ok(res) => res,
        Err(err) => {
            let msg = if err == MISSING_PRODUCT_MAP_MESSAGE {
                MISSING_PRODUCT_MAP_MESSAGE.to_string()
            } else {
                cause_text(&err, &[])
            };
            ProductCommandResult {
                exit_code: 1,
                message: if msg.is_empty() {
                    "The planned run could not start.".to_string()
                } else {
                    msg
                },
                issue: issue_num,
                created,
                started: false,
                handoff: None,
            }
        }
    }
}

fn format_parts_table(parts: &[ProductPartCounts]) -> Vec<String> {
    let headers = ["Part", "Stories pass", "Stale", "Not run"];
    let rows: Vec<[String; 4]> = parts
        .iter()
        .map(|part| {
            [
                part.part.clone(),
                format!("{} of {}", part.counts.pass, part.counts.total),
                part.counts.stale.to_string(),
                part.counts.not_run.to_string(),
            ]
        })
        .collect();
    let mut widths = [
        headers[0].len(),
        headers[1].len(),
        headers[2].len(),
        headers[3].len(),
    ];
    for row in &rows {
        for (i, cell) in row.iter().enumerate() {
            if cell.len() > widths[i] {
                widths[i] = cell.len();
            }
        }
    }
    let format_row = |cells: [&str; 4]| -> String {
        format!(
            "{:<w0$}  {:<w1$}  {:<w2$}  {}",
            cells[0],
            cells[1],
            cells[2],
            cells[3],
            w0 = widths[0],
            w1 = widths[1],
            w2 = widths[2],
        )
    };
    let mut out = Vec::with_capacity(rows.len() + 1);
    out.push(format_row(headers));
    for row in &rows {
        out.push(format_row([
            row[0].as_str(),
            row[1].as_str(),
            row[2].as_str(),
            row[3].as_str(),
        ]));
    }
    out
}

pub fn run_product(
    input: &ProductCommandInput<'_>,
    ports: &dyn ProductPorts,
) -> ProductCommandResult {
    if input.command == "start" {
        return product_start(input, ports);
    }
    let step = (|| -> Result<ProductCommandResult, String> {
        let product = read_product(input.cwd, ports)?;
        let warning = product_warnings(&product);
        if input.command == "next" {
            let next = product_next(input.cwd, input.through, input.base, ports)?;
            let mut lines = Vec::new();
            lines.extend(warning);
            lines.extend(next.warnings);
            if !next.guidance.is_empty() {
                lines.push(next.guidance);
            }
            for w in &next.waves {
                let cyc = if w.cyclic == Some(true) {
                    " (cycle)"
                } else {
                    ""
                };
                lines.push(format!("Wave {}{cyc}: {}.", w.wave, w.runs.join(", ")));
            }
            if next.ready.is_empty() {
                lines.push("Can start now: none.".to_string());
            } else {
                lines.push(format!("Can start now: {}.", next.ready.join(", ")));
            }
            let through_flag = input
                .through
                .map(|t| format!(" --through {t}"))
                .unwrap_or_default();
            for run in &next.ready {
                lines.push(format!("pdd product start {run}{through_flag}"));
            }
            for run_name in &next.ready {
                if let Some(planned) = product.runs.iter().find(|r| &r.run == run_name) {
                    if !planned.shared_surfaces.is_empty() {
                        lines.push(format!(
                            "{run_name}: shared surfaces: {}.",
                            planned.shared_surfaces.join(", ")
                        ));
                    }
                }
            }
            for row in &next.waiting {
                let shared = if row.shared_surfaces.is_empty() {
                    String::new()
                } else {
                    format!(" (shared surfaces: {})", row.shared_surfaces.join(", "))
                };
                lines.push(format!(
                    "{}: waits for {}{shared}.",
                    row.run,
                    row.needs.join(", ")
                ));
            }
            return Ok(ProductCommandResult {
                exit_code: 0,
                message: lines.join("\n"),
                issue: None,
                created: false,
                started: false,
                handoff: None,
            });
        }
        if input.command != "status" {
            return Err("Unknown product command.".to_string());
        }
        let status = product_status(input.cwd, input.through, input.base, ports)?;
        let message = if input.json {
            serde_json::to_string(&status).unwrap_or_else(|_| "{}".to_string())
        } else {
            let base_part = match &status.base {
                Some(b) => {
                    let sha = status
                        .base_sha
                        .as_deref()
                        .map(|s| format!(" ({})", &s[..s.len().min(7)]))
                        .unwrap_or_default();
                    format!(" · Base: {b}{sha}")
                }
                None => String::new(),
            };
            let plan_file = if product.size == "small" {
                "map"
            } else {
                "plan"
            };
            let mut lines = vec![format!(
                "{} ({}, {} parts). Plan: product/{plan_file}.md{base_part}",
                status.name,
                status.size,
                product.parts.len()
            )];
            lines.extend(warning);
            lines.extend(status.warnings.clone());
            lines.extend(format_parts_table(&status.parts));
            for w in &status.waves {
                let cyc = if w.cyclic == Some(true) {
                    " (cycle)"
                } else {
                    ""
                };
                lines.push(format!("Wave {}{cyc}: {}.", w.wave, w.runs.join(", ")));
            }
            for run in &status.runs {
                let shared = if run.shared_surfaces.is_empty() {
                    String::new()
                } else {
                    format!(" · shared surfaces: {}", run.shared_surfaces.join(", "))
                };
                let issue = run
                    .issue
                    .map(|n| format!(" · issue #{n}"))
                    .unwrap_or_default();
                let from_pr = run
                    .from_pr
                    .map(|n| format!(" · from PR #{n}"))
                    .unwrap_or_default();
                lines.push(format!(
                    "{}: {}{shared}{issue}{from_pr}",
                    run.run, run.state
                ));
            }
            for slice in &status.slices {
                lines.push(format!(
                    "Slice {}: {} of {} pass.",
                    slice.slice, slice.counts.pass, slice.counts.total
                ));
            }
            let ready_str = if status.ready.is_empty() {
                "none".to_string()
            } else {
                status.ready.join(", ")
            };
            let q_str = if status.questions.is_empty() {
                "none".to_string()
            } else {
                status.questions.join(", ")
            };
            lines.push(format!(
                "Can start now: {ready_str}. Questions open: {q_str}."
            ));
            for base_name in &status.comparison_bases {
                lines.push(format!(
                    "Compared with your local {base_name}. Run git pull to see changes merged on GitHub."
                ));
            }
            let has_stale = status.parts.iter().any(|p| p.counts.stale > 0)
                || status.slices.iter().any(|sl| sl.counts.stale > 0);
            if has_stale {
                lines.push(
                    "Stale = passed on older files; a contract or prompt changed since."
                        .to_string(),
                );
            }
            lines.join("\n")
        };
        Ok(ProductCommandResult {
            exit_code: 0,
            message,
            issue: None,
            created: false,
            started: false,
            handoff: None,
        })
    })();

    match step {
        Ok(r) => r,
        Err(err) => {
            let msg = if err == MISSING_PRODUCT_MAP_MESSAGE {
                MISSING_PRODUCT_MAP_MESSAGE.to_string()
            } else {
                cause_text(&err, &[])
            };
            ProductCommandResult {
                exit_code: 1,
                message: if msg.is_empty() {
                    "The product could not be read.".to_string()
                } else {
                    msg
                },
                issue: None,
                created: false,
                started: false,
                handoff: None,
            }
        }
    }
}
