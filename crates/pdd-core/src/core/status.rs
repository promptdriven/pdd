// Prompt: prompts/pdd-core/status.prompt.md

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

use crate::core::discovery::normalize_text;
use crate::core::files::FoundTestsView;
use crate::core::paths::resolve_user_path_with_root;
use crate::core::prove::verify_config::{
    match_verify_paths, project_status_verify, StatusVerifyView, VerifyConfig,
};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InstructionStatus {
    pub instruction_file: Option<String>,
    pub has_pdd_block: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StatusCounts {
    pub prompts: usize,
    pub stories: usize,
    pub tests: usize,
    pub orphans: usize,
    pub warnings: usize,
    pub verify_paths: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StatusFileOwner {
    pub path: String,
    pub owner: Option<String>,
    pub owners: Vec<String>,
    pub source: Option<String>,
    pub certain: bool,
    pub note: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StatusView {
    pub schema_version: String,
    pub root: String,
    pub instruction_file: Option<String>,
    pub has_pdd_block: bool,
    pub counts: StatusCounts,
    pub prompts: Vec<String>,
    pub stories: Vec<String>,
    pub tests: Vec<String>,
    pub orphans: Vec<String>,
    pub verify: StatusVerifyView,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub changed: Option<Vec<String>>,
    pub files: Vec<StatusFileOwner>,
}

pub use crate::core::prove::verify_config::LoadedVerifyConfigPort;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunStatusResult {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

pub trait StatusPorts {
    fn resolve_root(&mut self, cwd: &str) -> Option<String>;
    fn find_tests(&mut self, root: &str) -> Option<FoundTestsView>;
    fn changed_files(&mut self, root: &str) -> Vec<String>;
    fn read_instruction(&mut self, root: &str) -> Option<InstructionStatus>;
    fn load_config(&mut self, root: &str) -> Option<LoadedVerifyConfigPort>;
    fn find_owners(&mut self, path: &str) -> Option<StatusFileOwner>;
    fn cwd_rel(&self) -> &str {
        ""
    }
}

pub fn has_balanced_pdd_block(text: &str) -> bool {
    let norm = normalize_text(text);
    let mut start_line: Option<usize> = None;
    let mut end_line: Option<usize> = None;
    let mut start_count = 0usize;
    let mut end_count = 0usize;

    for (idx, line) in norm.lines().enumerate() {
        let t = line.trim();
        if t == "<!-- pdd:start -->" {
            start_count += 1;
            start_line = Some(idx);
        } else if t == "<!-- pdd:end -->" {
            end_count += 1;
            end_line = Some(idx);
        }
    }

    start_count == 1 && end_count == 1 && start_line < end_line
}

pub fn inspect_status<P: StatusPorts>(
    cwd: &str,
    paths: &[String],
    changed: bool,
    ports: &mut P,
) -> Result<StatusView, (i32, String)> {
    let Some(root) = ports.resolve_root(cwd) else {
        return Err((2, "pdd status works inside a Git repository.\n".to_string()));
    };

    let cwd_rel = ports.cwd_rel().to_string();
    let mut validated_explicit = Vec::with_capacity(paths.len());
    for raw in paths {
        let res = resolve_user_path_with_root(Some(&root), &cwd_rel, raw);
        if !res.ok {
            return Err((2, format!("{}\n", res.error.unwrap_or_default())));
        }
        validated_explicit.push(res.path.unwrap());
    }

    let found = ports.find_tests(&root).unwrap_or(FoundTestsView {
        discovery_visible: Vec::new(),
        visible: Vec::new(),
        stories: Vec::new(),
        tests: Vec::new(),
        orphans: Vec::new(),
        warnings: Vec::new(),
    });

    let instr = ports.read_instruction(&root).unwrap_or(InstructionStatus {
        instruction_file: None,
        has_pdd_block: false,
    });

    let loaded_cfg = ports.load_config(&root);
    let verify_cfg = match loaded_cfg {
        Some(c) => VerifyConfig {
            configured: c.test.is_some() || !c.paths.is_empty(),
            load_status: if c.errors.is_empty() {
                "ok".to_string()
            } else {
                "invalid".to_string()
            },
            source: Some("pdd.json".to_string()),
            test: c.test,
            report: None,
            formal_command: None,
            mutation_command: None,
            paths: c.paths,
            errors: c.errors,
        },
        None => VerifyConfig {
            configured: false,
            load_status: "absent".to_string(),
            source: None,
            test: None,
            report: None,
            formal_command: None,
            mutation_command: None,
            paths: Vec::new(),
            errors: Vec::new(),
        },
    };

    let changed_opt = if changed {
        let mut ch = ports.changed_files(&root);
        ch.sort();
        ch.dedup();
        Some(ch)
    } else {
        None
    };

    let mut target_set = BTreeSet::new();
    for p in &validated_explicit {
        target_set.insert(p.clone());
    }
    if let Some(ch) = &changed_opt {
        for p in ch {
            target_set.insert(p.clone());
        }
    }
    let target_paths: Vec<String> = target_set.into_iter().collect();

    let match_res = match_verify_paths(&verify_cfg, &target_paths);
    let matched_ids: Vec<String> = match_res.matched.iter().map(|m| m.id.clone()).collect();
    let verify_view = project_status_verify(&verify_cfg, &matched_ids);

    let mut files = Vec::new();
    for p in &target_paths {
        let entry = ports.find_owners(p).unwrap_or(StatusFileOwner {
            path: p.clone(),
            owner: None,
            owners: Vec::new(),
            source: None,
            certain: true,
            note: String::new(),
        });
        files.push(entry);
    }

    let mut prompts = found.discovery_visible;
    prompts.sort();
    prompts.dedup();

    let mut stories: Vec<String> = found.stories.into_iter().map(|s| s.path).collect();
    stories.sort();
    stories.dedup();

    let mut tests: Vec<String> = found.tests.into_iter().map(|t| t.path).collect();
    tests.sort();
    tests.dedup();

    let mut orphans: Vec<String> = found.orphans.into_iter().map(|o| o.path).collect();
    orphans.sort();
    orphans.dedup();

    let counts = StatusCounts {
        prompts: prompts.len(),
        stories: stories.len(),
        tests: tests.len(),
        orphans: orphans.len(),
        warnings: found.warnings.len(),
        verify_paths: verify_view.paths.len(),
    };

    Ok(StatusView {
        schema_version: "pdd.status.v1".to_string(),
        root,
        instruction_file: instr.instruction_file,
        has_pdd_block: instr.has_pdd_block,
        counts,
        prompts,
        stories,
        tests,
        orphans,
        verify: verify_view,
        changed: changed_opt,
        files,
    })
}

fn plural(n: usize, singular: &str, plural: &str) -> String {
    if n == 1 {
        format!("1 {singular}")
    } else {
        format!("{n} {plural}")
    }
}

pub fn format_status_human(view: &StatusView, has_explicit_paths: bool) -> String {
    let mut lines: Vec<String> = Vec::new();

    let mut line1 = format!(
        "PDD status: {}, {}, {}",
        plural(view.counts.prompts, "prompt", "prompts"),
        plural(view.counts.stories, "Story", "Stories"),
        plural(view.counts.tests, "test", "tests")
    );
    if view.counts.orphans > 0 {
        line1.push_str(&format!(
            ", {}",
            plural(view.counts.orphans, "orphan", "orphans")
        ));
    }
    lines.push(line1);

    if view.has_pdd_block {
        let f = view.instruction_file.as_deref().unwrap_or("AGENTS.md");
        lines.push(format!("Repo init: ready ({f})"));
    } else {
        lines.push("Repo init: not initialized".to_string());
    }

    let mut fm_line = format!(
        "Feature Map: {}",
        plural(view.counts.verify_paths, "path", "paths")
    );
    if let Some(t) = &view.verify.test {
        fm_line.push_str(&format!(" · test: {t}"));
    }
    lines.push(fm_line);

    if !view.verify.paths.is_empty() {
        let shown: Vec<&str> = view
            .verify
            .paths
            .iter()
            .take(4)
            .map(|p| p.id.as_str())
            .collect();
        let mut p_line = format!("  paths: {}", shown.join(", "));
        if view.verify.paths.len() > 4 {
            p_line.push_str(&format!(" +{} more", view.verify.paths.len() - 4));
        }
        lines.push(p_line);
    }

    if let Some(ch) = &view.changed {
        if ch.is_empty() {
            lines.push("Changed files: none".to_string());
        } else {
            lines.push(format!("Changed files ({}):", ch.len()));
        }
    }

    if !view.files.is_empty() {
        let max_files = if has_explicit_paths {
            view.files.len()
        } else {
            // Reserve 1 line for optional "Touched verify paths" and 1 line for "+K more"
            let reserved = if view.verify.matched.is_empty() { 0 } else { 1 };
            let avail = 12usize.saturating_sub(lines.len() + reserved);
            if view.files.len() <= avail {
                view.files.len()
            } else {
                avail.saturating_sub(1)
            }
        };
        for f in view.files.iter().take(max_files) {
            if let Some(owner) = &f.owner {
                let src = f.source.as_deref().unwrap_or("header");
                lines.push(format!("  {}: {owner} ({src})", f.path));
            } else {
                lines.push(format!("  {}: unowned", f.path));
            }
        }
        if view.files.len() > max_files {
            lines.push(format!("  ... +{} more", view.files.len() - max_files));
        }
    }

    if !view.verify.matched.is_empty() {
        lines.push(format!(
            "Touched verify paths: {}",
            view.verify.matched.join(", ")
        ));
    }

    if !has_explicit_paths && lines.len() > 12 {
        lines.truncate(12);
    }

    let mut out = lines.join("\n");
    out.push('\n');
    out
}

pub fn run_status<P: StatusPorts>(
    cwd: &str,
    paths: &[String],
    changed: bool,
    json: bool,
    ports: &mut P,
) -> RunStatusResult {
    match inspect_status(cwd, paths, changed, ports) {
        Err((code, stderr)) => RunStatusResult {
            exit_code: code,
            stdout: String::new(),
            stderr,
        },
        Ok(view) => {
            let stdout = if json {
                format!("{}\n", serde_json::to_string(&view).unwrap())
            } else {
                format_status_human(&view, !paths.is_empty())
            };
            RunStatusResult {
                exit_code: 0,
                stdout,
                stderr: String::new(),
            }
        }
    }
}
