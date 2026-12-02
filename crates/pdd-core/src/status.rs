use crate::discovery::discover_project;
use crate::ownership::changed_map::{analyze_changed_map, ChangedMapRequest};
use crate::ownership::{find_owners, normalize_candidate_rel};
use crate::verify_paths::{load_verify_config, match_verify_paths};
use pdd_infra::fs_safe::read_bounded_utf8;
use pdd_infra::git::{git_exec, git_root, merge_base, resolve_default_base_ref, split_null_tokens};
use pdd_infra::path::{is_canonical_repo_path, rel_posix};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde::Serialize;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

const PDD_START: &str = "<!-- pdd:start -->";
const PDD_END: &str = "<!-- pdd:end -->";
const INSTRUCTION_MAX_BYTES: usize = 256 * 1024;

#[derive(Debug, Clone, Serialize)]
pub struct StatusCounts {
    prompts: usize,
    stories: usize,
    tests: usize,
    orphans: usize,
    warnings: usize,
    verify_paths: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct StatusVerifyPathSummary {
    id: String,
    name: String,
    when: Vec<String>,
    needs: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct StatusVerifySection {
    test: Option<String>,
    paths: Vec<StatusVerifyPathSummary>,
    matched: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    errors: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct StatusFileRow {
    path: String,
    owner: Option<String>,
    owners: Vec<String>,
    source: Option<String>,
    certain: bool,
    note: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct StatusView {
    schema_version: &'static str,
    root: String,
    instruction_file: Option<String>,
    has_pdd_block: bool,
    counts: StatusCounts,
    prompts: Vec<String>,
    stories: Vec<String>,
    tests: Vec<String>,
    orphans: Vec<String>,
    verify: StatusVerifySection,
    #[serde(skip_serializing_if = "Option::is_none")]
    changed: Option<Vec<String>>,
    files: Vec<StatusFileRow>,
}

impl StatusView {
    pub fn has_pdd_block(&self) -> bool {
        self.has_pdd_block
    }

    pub fn instruction_file(&self) -> Option<&str> {
        self.instruction_file.as_deref()
    }

    pub fn changed(&self) -> Option<&[String]> {
        self.changed.as_deref()
    }

    pub fn files(&self) -> &[StatusFileRow] {
        &self.files
    }
}

fn has_balanced_pdd_block(text: &str) -> bool {
    let mut starts = Vec::new();
    let mut ends = Vec::new();
    for (idx, raw_line) in text.split('\n').enumerate() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if line == PDD_START {
            starts.push(idx);
        }
        if line == PDD_END {
            ends.push(idx);
        }
    }
    starts.len() == 1 && ends.len() == 1 && starts[0] < ends[0]
}

fn read_instruction_block_state(root: &Path) -> (Option<String>, bool) {
    let real_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    for name in ["CLAUDE.md", "AGENTS.md"] {
        let full = root.join(name);
        let Ok(meta) = fs::symlink_metadata(&full) else {
            continue;
        };
        let target = if meta.file_type().is_symlink() {
            let Ok(resolved) = fs::canonicalize(&full) else {
                return (Some(name.to_string()), false);
            };
            let rel = rel_posix(&real_root, &resolved);
            let valid_in_root =
                rel.is_some_and(|r| !r.is_empty() && !r.starts_with("..")) && resolved.is_file();
            if !valid_in_root {
                return (Some(name.to_string()), false);
            }
            resolved
        } else {
            full
        };
        match read_bounded_utf8(&target, INSTRUCTION_MAX_BYTES, true) {
            Ok(content) => return (Some(name.to_string()), has_balanced_pdd_block(&content)),
            Err(_) => return (Some(name.to_string()), false),
        }
    }
    (None, false)
}

fn detect_changed_files(root: &Path) -> Vec<String> {
    let mut found: BTreeSet<String> = BTreeSet::new();

    let cm = analyze_changed_map(ChangedMapRequest {
        cwd: root,
        files: &[],
        from: None,
        all: false,
        branch: false,
    });
    if cm.ok() {
        if let Some(rep) = cm.report() {
            for p in rep.scope().files() {
                if is_canonical_repo_path(p) {
                    found.insert(p.clone());
                }
            }
        }
    }

    let status = git_exec(
        root,
        &["status", "--porcelain", "-z", "--untracked-files=all"],
    );
    if status.ok() {
        let tokens = split_null_tokens(&status.stdout_utf8());
        let mut i = 0usize;
        while i < tokens.len() {
            let entry = &tokens[i];
            if entry.len() >= 4 {
                let b0 = entry.as_bytes()[0] as char;
                let path = &entry[3..];
                if is_canonical_repo_path(path) {
                    found.insert(path.to_string());
                }
                if (b0 == 'R' || b0 == 'C') && i + 1 < tokens.len() {
                    i += 1;
                }
            }
            i += 1;
        }
    }

    let diff = git_exec(root, &["diff", "--name-only", "-z", "HEAD"]);
    if diff.ok() {
        for path in split_null_tokens(&diff.stdout_utf8()) {
            if is_canonical_repo_path(&path) {
                found.insert(path);
            }
        }
    }

    if let Some(base_ref) = resolve_default_base_ref(root) {
        let mb = merge_base(root, "HEAD", &base_ref);
        let head_out = git_exec(root, &["rev-parse", "HEAD"]);
        let head_sha = if head_out.ok() {
            let s = head_out.stdout_utf8().trim().to_string();
            if s.is_empty() {
                None
            } else {
                Some(s)
            }
        } else {
            None
        };
        if let (Some(base_sha), Some(head)) = (mb, head_sha) {
            if base_sha != head {
                let range = format!("{base_sha}...HEAD");
                let branch_diff = git_exec(root, &["diff", "--name-only", "-z", &range]);
                if branch_diff.ok() {
                    for path in split_null_tokens(&branch_diff.stdout_utf8()) {
                        if is_canonical_repo_path(&path) {
                            found.insert(path);
                        }
                    }
                }
            }
        }
    }

    found.into_iter().collect()
}

pub fn inspect_status(
    cwd: &Path,
    paths: &[String],
    changed: bool,
) -> Result<StatusView, (i32, String)> {
    let Some(root) = git_root(cwd) else {
        return Err((2, "pdd status works inside a Git repository.".to_string()));
    };
    let base = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    let mut explicit_paths = Vec::with_capacity(paths.len());
    for typed in paths {
        let rel = normalize_candidate_rel(&root, &base.join(typed))
            .filter(|r| is_canonical_repo_path(r))
            .ok_or_else(|| {
                (
                    2,
                    format!("{typed} is not a file path inside this repository."),
                )
            })?;
        explicit_paths.push(rel);
    }

    let changed_files = if changed {
        detect_changed_files(&root)
    } else {
        Vec::new()
    };
    let mut target_set: BTreeSet<String> = explicit_paths.into_iter().collect();
    target_set.extend(changed_files.iter().cloned());
    let target_paths: Vec<String> = target_set.into_iter().collect();

    let discovered =
        discover_project(&root, true).map_err(|e| (e.exit_code(), e.message().to_string()))?;
    let mut prompt_paths: Vec<String> = discovered
        .discovery_visible()
        .iter()
        .filter(|p| p.ends_with(".prompt.md"))
        .cloned()
        .collect();
    prompt_paths.sort();

    let ownership_rows: Vec<StatusFileRow> = if target_paths.is_empty() {
        Vec::new()
    } else {
        find_owners(&root, &target_paths, None)
            .files()
            .iter()
            .map(|r| StatusFileRow {
                path: r.path().to_string(),
                owner: r.owner().map(String::from),
                owners: r.owners().to_vec(),
                source: r.source().map(String::from),
                certain: r.is_certain(),
                note: r.note().to_string(),
            })
            .collect()
    };

    let (instruction_file, has_pdd_block) = read_instruction_block_state(&root);
    let feature_map = load_verify_config(&root, None);
    let matched_verify = match_verify_paths(&feature_map, &target_paths);

    Ok(StatusView {
        schema_version: "pdd.status.v1",
        root: root.to_string_lossy().into_owned(),
        instruction_file,
        has_pdd_block,
        counts: StatusCounts {
            prompts: prompt_paths.len(),
            stories: discovered.stories().len(),
            tests: discovered.tests().len(),
            orphans: discovered.orphans().len(),
            warnings: discovered.warnings().len(),
            verify_paths: feature_map.paths().len(),
        },
        prompts: prompt_paths,
        stories: discovered
            .stories()
            .iter()
            .map(|s| s.path().to_string())
            .collect(),
        tests: discovered
            .tests()
            .iter()
            .map(|t| t.path().to_string())
            .collect(),
        orphans: discovered
            .orphans()
            .iter()
            .map(|o| o.path().to_string())
            .collect(),
        verify: StatusVerifySection {
            test: feature_map.test_cmd().map(String::from),
            paths: feature_map
                .paths()
                .iter()
                .map(|p| StatusVerifyPathSummary {
                    id: p.id().to_string(),
                    name: p.name().to_string(),
                    when: p.when().to_vec(),
                    needs: p.needs().to_vec(),
                })
                .collect(),
            matched: matched_verify
                .matched()
                .iter()
                .map(|m| m.recipe().id().to_string())
                .collect(),
            errors: feature_map.errors().to_vec(),
        },
        changed: if changed { Some(changed_files) } else { None },
        files: ownership_rows,
    })
}

pub fn format_status_text(view: &StatusView) -> String {
    let c = &view.counts;
    let orphan_part = if c.orphans > 0 {
        format!(
            ", {} orphan{}",
            c.orphans,
            if c.orphans == 1 { "" } else { "s" }
        )
    } else {
        String::new()
    };
    let init_text = if view.has_pdd_block {
        format!("ready ({})", view.instruction_file.as_deref().unwrap_or(""))
    } else {
        "not initialized (run `pdd init` to add the 4-line PDD block)".to_string()
    };
    let test_suffix = view
        .verify
        .test
        .as_deref()
        .map(|t| format!(" \u{00b7} test: {t}"))
        .unwrap_or_default();

    let mut lines = vec![
        format!(
            "PDD status: {} prompt{}, {} Stor{}, {} test{}{orphan_part}",
            c.prompts,
            if c.prompts == 1 { "" } else { "s" },
            c.stories,
            if c.stories == 1 { "y" } else { "ies" },
            c.tests,
            if c.tests == 1 { "" } else { "s" },
        ),
        format!("Repo init: {init_text}"),
        format!(
            "Feature Map: {} path{}{test_suffix}",
            c.verify_paths,
            if c.verify_paths == 1 { "" } else { "s" }
        ),
    ];

    for err in &view.verify.errors {
        lines.push(format!("  verify config error: {err}"));
    }
    if !view.verify.paths.is_empty() {
        let shown: Vec<String> = view
            .verify
            .paths
            .iter()
            .take(4)
            .map(|p| format!("{} ({})", p.id, p.name))
            .collect();
        let more = if view.verify.paths.len() > 4 {
            format!(" +{} more", view.verify.paths.len() - 4)
        } else {
            String::new()
        };
        lines.push(format!("  paths: {}{more}", shown.join(", ")));
    }
    if let Some(ref changed) = view.changed {
        let none_suffix = if changed.is_empty() { " none" } else { "" };
        lines.push(format!("Changed files ({}):{none_suffix}", changed.len()));
    }
    for row in &view.files {
        let label = match (&row.owner, &row.source) {
            (Some(owner), Some(src)) => format!("{owner} ({src})"),
            (Some(owner), None) => format!("{owner} ()"),
            (None, _) => "unowned".to_string(),
        };
        let note_part = if row.note.is_empty() {
            String::new()
        } else {
            format!(" \u{2014} {}", row.note)
        };
        lines.push(format!("  {}: {label}{note_part}", row.path));
    }
    if !view.verify.matched.is_empty() {
        lines.push(format!(
            "Touched verify paths: {}",
            view.verify.matched.join(", ")
        ));
    }
    format!("{}\n", lines.join("\n"))
}

pub fn run_status(cwd: &Path, paths: &[String], changed: bool, json: bool) -> i32 {
    match inspect_status(cwd, paths, changed) {
        Ok(view) => {
            let out = if json {
                format!(
                    "{}\n",
                    serde_json::to_string(&view).unwrap_or_else(|_| "{}".to_string())
                )
            } else {
                format_status_text(&view)
            };
            let _ = write_stdout_epipe_safe(&out);
            0
        }
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            code
        }
    }
}
