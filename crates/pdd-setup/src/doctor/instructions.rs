// Prompt: prompts/cli/doctor.prompt.md

use super::{DoctorFinding, DoctorReport};
use crate::install::path_diag::{clean_diag_text, shorten_home_path};
use crate::project::{inspect_pdd_blocks, BlockScope, InspectedBlockStatus};
use pdd_infra::git::git_root;
use serde::Serialize;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::Path;

#[derive(Debug, Clone, Serialize)]
pub struct DoctorInstructionFile {
    pub scope: String,
    pub path: String,
    pub status: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub deprecated_refs: Vec<String>,
    pub remediation: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DoctorInstructionsCheck {
    pub status: String,
    pub files: Vec<DoctorInstructionFile>,
    pub remediation: Option<String>,
}

fn display_instruction_path(
    scope: BlockScope,
    path: &Path,
    repo_root: Option<&Path>,
    home: &str,
) -> String {
    if scope == BlockScope::Repo {
        if let Some(root) = repo_root {
            if let Ok(rel) = path.strip_prefix(root) {
                let s = rel.to_string_lossy().replace('\\', "/");
                if !s.is_empty() && !s.starts_with("..") {
                    return clean_diag_text(&s);
                }
            }
        }
    }
    let home_opt = (!home.is_empty()).then_some(home);
    clean_diag_text(&shorten_home_path(&path.to_string_lossy(), home_opt))
}

pub(super) fn check_instructions_health(
    cwd: &Path,
    home: &str,
    env: &BTreeMap<String, String>,
) -> (DoctorInstructionsCheck, Vec<DoctorFinding>) {
    let inspected = inspect_pdd_blocks(cwd, Path::new(home), env);
    let repo_root = if !cwd.as_os_str().is_empty() {
        git_root(cwd).or_else(|| Some(cwd.to_path_buf()))
    } else {
        None
    };

    let mut files = Vec::new();
    let mut findings = Vec::new();
    let mut first_rem: Option<String> = None;

    for item in inspected {
        let shown = display_instruction_path(item.scope, &item.path, repo_root.as_deref(), home);
        let raw_path = item.path.to_string_lossy().into_owned();
        if item.status == InspectedBlockStatus::Stale {
            let detail = if item.deprecated_refs.is_empty() {
                "does not match current PDD instructions".to_string()
            } else {
                format!("references retired: {}", item.deprecated_refs.join(", "))
            };
            let msg = format!("Stale PDD instruction block in {shown} ({detail})");
            if first_rem.is_none() {
                first_rem = item.remediation.clone();
            }
            findings.push(DoctorFinding {
                check: "instructions".to_string(),
                severity: "warn".to_string(),
                code: "stale-pdd-block".to_string(),
                message: msg,
                path: Some(raw_path.clone()),
                remediation: item.remediation.clone(),
            });
        } else if item.status == InspectedBlockStatus::Malformed {
            let msg = format!(
                "Malformed PDD instruction markers in {shown} (expected one <!-- pdd:start --> followed by <!-- pdd:end -->)"
            );
            if first_rem.is_none() {
                first_rem = item.remediation.clone();
            }
            findings.push(DoctorFinding {
                check: "instructions".to_string(),
                severity: "warn".to_string(),
                code: "malformed-pdd-block".to_string(),
                message: msg,
                path: Some(raw_path.clone()),
                remediation: item.remediation.clone(),
            });
        }

        files.push(DoctorInstructionFile {
            scope: item.scope.as_str().to_string(),
            path: raw_path,
            status: item.status.as_str().to_string(),
            deprecated_refs: item.deprecated_refs,
            remediation: item.remediation,
        });
    }

    let status = if findings.is_empty() { "ok" } else { "warn" }.to_string();
    (
        DoctorInstructionsCheck {
            status,
            files,
            remediation: first_rem,
        },
        findings,
    )
}

pub(super) fn format_instructions_section(report: &DoctorReport, lines: &mut Vec<String>) {
    let check = &report.checks.instructions;
    if check.status == "ok" {
        if !check.files.is_empty() {
            let n = check.files.len();
            lines.push(format!(
                "✓ Instructions    {n} managed block{} current",
                if n == 1 { "" } else { "s" }
            ));
        }
        return;
    }

    let inst_findings: Vec<&DoctorFinding> = report
        .findings
        .iter()
        .filter(|f| f.check == "instructions")
        .collect();
    let count = inst_findings.len();
    lines.push(format!(
        "⚠ Instructions    {count} issue{} found",
        if count == 1 { "" } else { "s" }
    ));

    let mut fix_counts: HashMap<String, usize> = HashMap::new();
    let items: Vec<(String, Option<String>)> = inst_findings
        .iter()
        .map(|f| {
            let fix = f.remediation.as_deref().map(clean_diag_text);
            if let Some(ref fx) = fix {
                *fix_counts.entry(fx.clone()).or_insert(0) += 1;
            }
            (clean_diag_text(&f.message), fix)
        })
        .collect();
    let mut shared_fixes = Vec::new();
    let mut seen_shared = HashSet::new();
    for (bullet, fix) in items {
        lines.push(format!("  • {bullet}"));
        if let Some(fx) = fix {
            if fix_counts.get(&fx).copied().unwrap_or(0) == 1 {
                lines.push(format!("    fix: {fx}"));
            } else if seen_shared.insert(fx.clone()) {
                shared_fixes.push(fx);
            }
        }
    }
    for fx in shared_fixes {
        lines.push(format!("    fix: {fx}"));
    }
}
