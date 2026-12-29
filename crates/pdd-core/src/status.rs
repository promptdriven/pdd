// Prompt: prompts/cli/status.prompt.md

use crate::discovery::slice_plan::{plan_slices_with_options, RepoModeHints, SlicePlan};
use crate::discovery::{discover_project_with_files, sparse_story_dependencies};
use crate::ownership::changed_map::{
    evaluate_changed_map, format_evaluated_changed_map_text, ChangedMapEvalRequest, DriftedItem,
    EvaluatedChangedMapReport, ReminderItem,
};
use crate::ownership::{find_owners, normalize_candidate_rel};
use crate::verification_records::{inspect_staleness, StalenessWarning};
use crate::verify_paths::{load_verify_config, match_verify_paths};
use pdd_infra::fs_safe::read_bounded_utf8;
use pdd_infra::git::{git_root, git_workspace_files, sparse_scope_note, SPARSE_PATH_GUIDANCE};
use pdd_infra::path::is_canonical_repo_path;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::path::Path;

const PDD_START: &str = "<!-- pdd:start -->";
const PDD_END: &str = "<!-- pdd:end -->";
const INSTRUCTION_MAX_BYTES: usize = 256 * 1024;

/// Canonical 4-line Prompt Space instruction block shared by `pdd init`, `pdd setup`,
/// `pdd doctor`, and `pdd status`.
pub const PDD_BLOCK: &str = concat!(
    "<!-- pdd:start -->\n",
    "Build and run new apps, features, and behavior changes in Prompt Space first — write zero implementation code until the user asks to move to Code Space.\n",
    "Author or update the owning `.prompt.md`, mockups, and Story cases, then run `pdd lint --fix` and `pdd test --no-open`. Passing Stories finish Prompt Space when headless; when a person is present, also give them `pdd <PROMPT.md|STORY>` so they can use the working app.\n",
    "If a check fails, fix the prompt or test and re-run. If checks still fail or cannot run, stop and report the blocker — do not write implementation code past that blocker unless the person explicitly opts out. For access, help the person check `pdd request-access --status` and finish with `gh auth login` and `pdd request-access` as needed.\n",
    "Move to Code Space only when the user asks (and verify against the same Story cases and repo checks). Follow the installed `pdd` skill (`$pdd` in Codex; `/pdd` in Claude Code and Antigravity).\n",
    "<!-- pdd:end -->",
);
const FILES_GROUP_THRESHOLD: usize = 20;
const DISCOVERY_WARNINGS_DISPLAY_LIMIT: usize = 20;
const NON_GIT_MESSAGE: &str =
    "pdd status needs a Git repository.\nFix: run it inside your project, or run `git init`.";

#[derive(Debug, Clone, Copy)]
pub struct StatusRequest<'a> {
    pub cwd: &'a Path,
    pub paths: &'a [String],
    pub files: bool,
    pub slices: bool,
    pub changed: bool,
    pub from: Option<&'a str>,
    pub branch: bool,
    pub all: bool,
    pub check: bool,
    pub json: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct StatusCounts {
    prompts: usize,
    stories: usize,
    tests: usize,
    orphans: usize,
    discovery_warnings: usize,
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
pub struct StatusCheckSummary {
    ok: bool,
    exit_code: i32,
    drifted: Vec<DriftedItem>,
    reminders: Vec<ReminderItem>,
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

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StatusInstructionFile {
    pub file: String,
    pub status: &'static str,
    pub has_pdd_block: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct StatusView {
    schema_version: &'static str,
    root: String,
    instruction_file: Option<String>,
    has_pdd_block: bool,
    instruction_files: Vec<StatusInstructionFile>,
    counts: StatusCounts,
    prompts: Vec<String>,
    stories: Vec<String>,
    tests: Vec<String>,
    orphans: Vec<String>,
    discovery_warnings: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    sparse_excluded_paths: Option<usize>,
    staleness: Vec<StalenessWarning>,
    verify: StatusVerifySection,
    #[serde(skip_serializing_if = "Option::is_none")]
    changed: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    changed_map: Option<EvaluatedChangedMapReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    check: Option<StatusCheckSummary>,
    #[serde(skip_serializing_if = "Option::is_none")]
    slices: Option<SlicePlan>,
    files: Vec<StatusFileRow>,
}

impl StatusView {
    pub fn has_pdd_block(&self) -> bool {
        self.has_pdd_block
    }

    pub fn instruction_file(&self) -> Option<&str> {
        self.instruction_file.as_deref()
    }

    pub fn instruction_files(&self) -> &[StatusInstructionFile] {
        &self.instruction_files
    }

    pub fn changed(&self) -> Option<&[String]> {
        self.changed.as_deref()
    }

    pub fn files(&self) -> &[StatusFileRow] {
        &self.files
    }

    pub fn discovery_warnings(&self) -> &[String] {
        &self.discovery_warnings
    }
}

/// Result of scanning raw instruction-file bytes for a managed
/// `<!-- pdd:start -->`...`<!-- pdd:end -->` block.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PddBlockSpan {
    Absent,
    Present { start: usize, end: usize },
    Malformed,
}

/// Scan raw instruction-file bytes for a single ordered `<!-- pdd:start -->`...`<!-- pdd:end -->`
/// marker pair. Strips `\r` only when paired with `\n` so `pdd status`, `pdd init`, and
/// `pdd doctor` classify line endings identically.
pub fn scan_pdd_block_bytes(raw: &[u8]) -> PddBlockSpan {
    let mut start = None;
    let mut end = None;
    let mut offset = 0usize;
    for raw_line in raw.split_inclusive(|&byte| byte == b'\n') {
        let line = match raw_line.strip_suffix(b"\n") {
            Some(line) => line.strip_suffix(b"\r").unwrap_or(line),
            None => raw_line,
        };
        let duplicate = if line == PDD_START.as_bytes() {
            start.replace(offset).is_some()
        } else if line == PDD_END.as_bytes() {
            end.replace(offset + line.len()).is_some()
        } else {
            false
        };
        if duplicate {
            return PddBlockSpan::Malformed;
        }
        offset += raw_line.len();
    }
    match (start, end) {
        (None, None) => PddBlockSpan::Absent,
        (Some(start), Some(end)) if start < end => PddBlockSpan::Present { start, end },
        _ => PddBlockSpan::Malformed,
    }
}

fn classify_pdd_block_text(text: &str) -> (&'static str, bool) {
    match scan_pdd_block_bytes(text.as_bytes()) {
        PddBlockSpan::Absent => ("absent", false),
        PddBlockSpan::Malformed => ("malformed", false),
        PddBlockSpan::Present { start, end } => {
            let span = text[start..end].replace("\r\n", "\n");
            if span == PDD_BLOCK {
                ("current", true)
            } else {
                ("outdated", true)
            }
        }
    }
}

fn inspect_one_instruction_file(
    root: &Path,
    real_root: &Path,
    name: &str,
) -> StatusInstructionFile {
    let full = root.join(name);
    let meta = match fs::symlink_metadata(&full) {
        Ok(m) => m,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            return StatusInstructionFile {
                file: name.to_string(),
                status: "missing",
                has_pdd_block: false,
            };
        }
        Err(_) => {
            return StatusInstructionFile {
                file: name.to_string(),
                status: "unreadable",
                has_pdd_block: false,
            };
        }
    };
    let target = if meta.file_type().is_symlink() {
        let Ok(resolved) = fs::canonicalize(&full) else {
            return StatusInstructionFile {
                file: name.to_string(),
                status: "unreadable",
                has_pdd_block: false,
            };
        };
        if !resolved.starts_with(real_root) {
            return StatusInstructionFile {
                file: name.to_string(),
                status: "outside_repo",
                has_pdd_block: false,
            };
        }
        if !resolved.is_file() {
            return StatusInstructionFile {
                file: name.to_string(),
                status: "unreadable",
                has_pdd_block: false,
            };
        }
        resolved
    } else if !meta.is_file() {
        return StatusInstructionFile {
            file: name.to_string(),
            status: "unreadable",
            has_pdd_block: false,
        };
    } else {
        full
    };
    match read_bounded_utf8(&target, INSTRUCTION_MAX_BYTES, true) {
        Ok(content) => {
            let (status, has_pdd_block) = classify_pdd_block_text(&content);
            StatusInstructionFile {
                file: name.to_string(),
                status,
                has_pdd_block,
            }
        }
        Err(_) => StatusInstructionFile {
            file: name.to_string(),
            status: "unreadable",
            has_pdd_block: false,
        },
    }
}

fn read_instruction_block_state(root: &Path) -> (Option<String>, bool, Vec<StatusInstructionFile>) {
    let real_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let files: Vec<StatusInstructionFile> = ["CLAUDE.md", "AGENTS.md"]
        .into_iter()
        .map(|name| inspect_one_instruction_file(root, &real_root, name))
        .collect();
    if let Some(found) = files.iter().find(|entry| entry.has_pdd_block) {
        return (Some(found.file.clone()), true, files);
    }
    let fallback = files
        .iter()
        .find(|entry| entry.status != "missing")
        .map(|entry| entry.file.clone());
    (fallback, false, files)
}

pub fn inspect_status_with_options(req: StatusRequest<'_>) -> Result<StatusView, (i32, String)> {
    let changed_mode = req.changed || req.from.is_some() || req.branch || req.check;
    if req.slices && (req.files || changed_mode || !req.paths.is_empty()) {
        return Err((
            2,
            "Cannot combine --slices with --files, --changed, --from, --branch, --check, or explicit file paths.".to_string(),
        ));
    }
    if req.files && changed_mode {
        return Err((
            2,
            "Cannot combine --files with --changed, --from, --branch, or --check.".to_string(),
        ));
    }
    if req.files && !req.paths.is_empty() {
        return Err((
            2,
            "pdd status --files does not accept explicit file paths.".to_string(),
        ));
    }
    if req.all && !req.files && !changed_mode {
        return Err((
            2,
            "Use --all with --files or with --changed / --check.".to_string(),
        ));
    }

    let Some(root) = git_root(req.cwd) else {
        return Err((2, NON_GIT_MESSAGE.to_string()));
    };

    let mut changed_files: Vec<String> = Vec::new();
    let mut changed_map_report: Option<EvaluatedChangedMapReport> = None;
    let mut changed_exit_code: i32 = 0;
    let target_paths: Vec<String>;

    if changed_mode {
        let eval_result = evaluate_changed_map(ChangedMapEvalRequest {
            cwd: req.cwd,
            files: req.paths,
            from: req.from,
            all: req.all,
            branch: req.branch,
            check: req.check,
        });
        if let Some(err) = eval_result.error() {
            let msg = if err == "This command works inside a Git repository." {
                NON_GIT_MESSAGE.to_string()
            } else {
                err.to_string()
            };
            return Err((eval_result.exit_code(), msg));
        }
        changed_exit_code = eval_result.exit_code();
        let report = eval_result.report.expect("report present");
        changed_files = report.scope().files().to_vec();
        target_paths = changed_files.clone();
        changed_map_report = Some(report);
    } else if !req.paths.is_empty() {
        let base = fs::canonicalize(req.cwd).unwrap_or_else(|_| req.cwd.to_path_buf());
        let mut explicit_paths: BTreeSet<String> = BTreeSet::new();
        for typed in req.paths {
            let rel = normalize_candidate_rel(&root, &base.join(typed))
                .filter(|r| is_canonical_repo_path(r))
                .ok_or_else(|| {
                    (
                        2,
                        format!("{typed} is not a file path inside this repository."),
                    )
                })?;
            explicit_paths.insert(rel);
        }
        target_paths = explicit_paths.into_iter().collect();
    } else {
        target_paths = Vec::new();
    }

    let listing =
        git_workspace_files(&root).map_err(|msg| (4, format!("git-files-unavailable: {msg}")))?;
    let discovered = discover_project_with_files(&root, Some(&listing.files), true)
        .map_err(|e| (e.exit_code(), e.message().to_string()))?;
    let mut prompt_paths: Vec<String> = discovered
        .discovery_visible()
        .iter()
        .filter(|p| p.ends_with(".prompt.md"))
        .cloned()
        .collect();
    prompt_paths.sort();

    let mut story_paths: Vec<String> = discovered
        .stories()
        .iter()
        .map(|s| s.path().to_string())
        .collect();
    story_paths.sort();

    let mut test_paths: Vec<String> = discovered
        .tests()
        .iter()
        .map(|t| t.path().to_string())
        .collect();
    test_paths.sort();

    let mut orphan_paths: Vec<String> = discovered
        .orphans()
        .iter()
        .map(|o| o.path().to_string())
        .collect();
    orphan_paths.sort();

    let ownership_rows: Vec<StatusFileRow> = if changed_mode
        && changed_map_report
            .as_ref()
            .is_some_and(|r| r.scope().kind() == "all")
    {
        let mut seen: HashSet<String> = HashSet::new();
        let mut out = Vec::new();
        if let Some(ref rep) = changed_map_report {
            for m in rep.modules() {
                if !seen.insert(m.path().to_string()) {
                    continue;
                }
                let owners = if m.owners().is_empty() {
                    vec![m.owner().to_string()]
                } else {
                    m.owners().to_vec()
                };
                let owner = owners
                    .first()
                    .cloned()
                    .or_else(|| Some(m.owner().to_string()));
                out.push(StatusFileRow {
                    path: m.path().to_string(),
                    owner,
                    owners,
                    source: m.source().map(String::from),
                    certain: m.is_certain(),
                    note: m.note().to_string(),
                });
            }
        }
        out
    } else if !target_paths.is_empty() {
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
    } else {
        Vec::new()
    };

    let (instruction_file, has_pdd_block, instruction_files) = read_instruction_block_state(&root);
    let verify_config = load_verify_config(&root, None);
    let matched_verify = match_verify_paths(&verify_config, &target_paths);

    let check_summary = if req.check {
        changed_map_report.as_ref().map(|rep| StatusCheckSummary {
            ok: rep.ok(),
            exit_code: changed_exit_code,
            drifted: rep.drifted().to_vec(),
            reminders: rep.reminders().to_vec(),
        })
    } else {
        None
    };

    let mut discovery_warnings = discovered.warnings().to_vec();
    for path in prompt_paths.iter().chain(&test_paths) {
        if fs::symlink_metadata(root.join(path))
            .is_err_and(|err| err.kind() == std::io::ErrorKind::NotFound)
        {
            discovery_warnings.push(format!(
                "Warning: {path}: discovery unavailable (file not found)."
            ));
        }
    }
    discovery_warnings.extend(
        sparse_story_dependencies(&discovered, &listing.sparse_exclusions, |_| true)
            .into_iter()
            .map(|(source, target)| format!("Warning: {source} requires {target}, which is absent from the sparse checkout. {SPARSE_PATH_GUIDANCE}")),
    );
    let discovery_warning_count = discovery_warnings.len();
    let staleness = if req.files || changed_mode {
        Vec::new()
    } else {
        let paths = prompt_paths.iter().filter(|prompt| {
            target_paths.is_empty()
                || target_paths.iter().any(|path| {
                    *prompt == path
                        || prompt
                            .strip_prefix(path)
                            .is_some_and(|rest| rest.starts_with('/'))
                })
        });
        inspect_staleness(&discovered, paths.cloned())
    };

    let slices = if req.slices {
        let plan_text = fs::read_to_string(root.join("product/plan.md")).ok();
        let svg_screens = listing
            .files
            .iter()
            .filter(|p| p.to_ascii_lowercase().ends_with(".ui.svg"))
            .count();
        let has_design_or_screens = listing.files.iter().any(|p| p == "product/design.md")
            || fs::read_to_string(root.join("product/map.md"))
                .ok()
                .is_some_and(|m| m.contains("## Screens"));
        let ui_screens = if svg_screens > 0 {
            svg_screens
        } else if has_design_or_screens {
            1
        } else {
            0
        };
        let mut parts_set: BTreeSet<String> = BTreeSet::new();
        for p in &prompt_paths {
            if let Some(rest) = p.strip_prefix("prompts/") {
                if let Some((part, _)) = rest.split_once('/') {
                    if part != "views" {
                        parts_set.insert(part.to_string());
                    }
                }
            }
        }
        let hints = RepoModeHints {
            prompt_count: prompt_paths.len(),
            ui_screen_count: ui_screens,
            part_count: parts_set.len(),
            total_pdd_files: prompt_paths.len() + story_paths.len() + test_paths.len() + ui_screens,
        };
        Some(plan_slices_with_options(
            plan_text.as_deref(),
            Some("product/plan.md"),
            Some(&hints),
            Some(&story_paths),
        ))
    } else {
        None
    };

    Ok(StatusView {
        schema_version: "pdd.status.v1",
        root: root.to_string_lossy().into_owned(),
        instruction_file,
        has_pdd_block,
        instruction_files,
        counts: StatusCounts {
            prompts: prompt_paths.len(),
            stories: story_paths.len(),
            tests: test_paths.len(),
            orphans: orphan_paths.len(),
            discovery_warnings: discovery_warning_count,
            warnings: discovery_warning_count,
            verify_paths: verify_config.paths().len(),
        },
        prompts: prompt_paths,
        stories: story_paths,
        tests: test_paths,
        orphans: orphan_paths,
        discovery_warnings,
        sparse_excluded_paths: (!listing.sparse_exclusions.is_empty())
            .then_some(listing.sparse_exclusions.len()),
        staleness,
        verify: StatusVerifySection {
            test: verify_config.test_cmd().map(String::from),
            paths: verify_config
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
            errors: verify_config.errors().to_vec(),
        },
        changed: if changed_mode {
            Some(changed_files)
        } else {
            None
        },
        changed_map: changed_map_report,
        check: check_summary,
        slices,
        files: ownership_rows,
    })
}

pub fn inspect_status(
    cwd: &Path,
    paths: &[String],
    changed: bool,
) -> Result<StatusView, (i32, String)> {
    inspect_status_with_options(StatusRequest {
        cwd,
        paths,
        files: false,
        slices: false,
        changed,
        from: None,
        branch: false,
        all: false,
        check: false,
        json: false,
    })
}

fn posix_dirname(path: &str) -> &str {
    match path.rfind('/') {
        Some(0) => "/",
        Some(idx) => &path[..idx],
        None => ".",
    }
}

fn format_file_section(label: &str, items: &[String], all: bool) -> Vec<String> {
    if items.is_empty() {
        return vec![format!("{label} (0): none")];
    }
    let mut lines = vec![format!("{label} ({}):", items.len())];
    if all || items.len() <= FILES_GROUP_THRESHOLD {
        for item in items {
            lines.push(format!("  {item}"));
        }
        return lines;
    }
    let mut counts_by_folder: BTreeMap<String, usize> = BTreeMap::new();
    for item in items {
        let dir = posix_dirname(item);
        let folder = if dir == "." {
            "./".to_string()
        } else {
            format!("{dir}/")
        };
        *counts_by_folder.entry(folder).or_insert(0) += 1;
    }
    for (folder, count) in counts_by_folder {
        lines.push(format!("  {folder} ({count})"));
    }
    lines.push(format!(
        "  (run pdd status --files --all or --json for all {} paths)",
        items.len()
    ));
    lines
}

fn format_files_lines(view: &StatusView, all: bool) -> Vec<String> {
    let mut lines = Vec::new();
    lines.extend(format_file_section("Prompts", &view.prompts, all));
    lines.extend(format_file_section("Stories", &view.stories, all));
    lines.extend(format_file_section("Tests", &view.tests, all));
    if !view.orphans.is_empty() {
        lines.extend(format_file_section("Orphans", &view.orphans, all));
    }
    lines
}

fn format_status_lines(view: &StatusView, check: bool) -> Vec<String> {
    if let Some(ref changed_map) = view.changed_map {
        let scope_label = changed_map.scope().kind();
        let heading = if check {
            format!("pdd status --changed --check ({scope_label})")
        } else {
            format!("pdd status --changed ({scope_label})")
        };
        let rendered = format_evaluated_changed_map_text(changed_map, &heading);
        let trimmed = rendered.strip_suffix('\n').unwrap_or(&rendered);
        let mut lines: Vec<String> = trimmed.split('\n').map(ToString::to_string).collect();
        if !view.verify.matched.is_empty() {
            lines.push(format!(
                "Touched verify paths: {}",
                view.verify.matched.join(", ")
            ));
        }
        for err in &view.verify.errors {
            lines.push(format!("  verify config error: {err}"));
        }
        return lines;
    }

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
    let mut repair_notes: Vec<String> = Vec::new();
    let mut init_notes: Vec<String> = Vec::new();
    for entry in &view.instruction_files {
        match entry.status {
            "current" => {}
            "missing" if entry.file == "CLAUDE.md" => {}
            "missing" => init_notes.push(format!("{} missing", entry.file)),
            "outdated" => init_notes.push(format!("{} outdated", entry.file)),
            "absent" => init_notes.push(format!("{} has no PDD block", entry.file)),
            "malformed" => repair_notes.push(format!("{} has malformed PDD markers", entry.file)),
            "outside_repo" => {
                repair_notes.push(format!("{} symlink points outside repo", entry.file))
            }
            "unreadable" => repair_notes.push(format!("{} is unreadable", entry.file)),
            other => repair_notes.push(format!("{} {other}", entry.file)),
        }
    }
    let init_text = if view.has_pdd_block {
        let base = format!("ready ({})", view.instruction_file.as_deref().unwrap_or(""));
        let mut parts: Vec<String> = Vec::new();
        if !repair_notes.is_empty() {
            parts.push(format!("{} (fix manually)", repair_notes.join(", ")));
        }
        if !init_notes.is_empty() {
            parts.push(format!("{} (run pdd init)", init_notes.join(", ")));
        }
        if parts.is_empty() {
            base
        } else {
            format!("{base} — {}", parts.join("; "))
        }
    } else if !repair_notes.is_empty() {
        format!("optional — {} (fix manually)", repair_notes.join(", "))
    } else {
        "optional (run pdd init to add the 4-line PDD block)".to_string()
    };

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
    ];

    if !view.verify.paths.is_empty() || view.verify.test.is_some() || !view.verify.errors.is_empty()
    {
        let test_suffix = view
            .verify
            .test
            .as_deref()
            .map(|t| format!(" \u{00b7} test: {t}"))
            .unwrap_or_default();
        lines.push(format!(
            "Verify paths (pdd.json): {} path{}{test_suffix}",
            c.verify_paths,
            if c.verify_paths == 1 { "" } else { "s" }
        ));
    }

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
    if !view.verify.matched.is_empty() {
        lines.push(format!(
            "Touched verify paths: {}",
            view.verify.matched.join(", ")
        ));
    }
    if !view.discovery_warnings.is_empty() {
        lines.push(format!(
            "Discovery warnings ({}):",
            view.discovery_warnings.len()
        ));
        for warning in view
            .discovery_warnings
            .iter()
            .take(DISCOVERY_WARNINGS_DISPLAY_LIMIT)
        {
            lines.push(format!("  {warning}"));
        }
        if view.discovery_warnings.len() > DISCOVERY_WARNINGS_DISPLAY_LIMIT {
            lines.push(format!(
                "  ... +{} more (run pdd status --json for all {} discovery warnings)",
                view.discovery_warnings.len() - DISCOVERY_WARNINGS_DISPLAY_LIMIT,
                view.discovery_warnings.len()
            ));
        }
        lines.push("  (run pdd lint for full prompt/Story warnings)".to_string());
    }

    for warning in &view.staleness {
        lines.push(format!("Warning: {warning}"));
    }

    for row in &view.files {
        let label = match (&row.owner, &row.source) {
            (Some(owner), Some(src)) => format!("{owner} ({src})"),
            (Some(owner), None) => format!("{owner} (null)"),
            (None, _) => "unowned".to_string(),
        };
        let note_suffix = if row.note.is_empty() {
            String::new()
        } else {
            format!(" \u{2014} {}", row.note)
        };
        lines.push(format!("  {}: {label}{note_suffix}", row.path));
    }
    lines
}

pub fn format_status_text(view: &StatusView) -> String {
    format!(
        "{}\n",
        format_status_lines(view, view.check.is_some()).join("\n")
    )
}

pub fn run_status_with_options(req: StatusRequest<'_>) -> i32 {
    let view = match inspect_status_with_options(req) {
        Ok(v) => v,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };
    if req.slices {
        if let Some(ref plan) = view.slices {
            if req.json {
                let payload = format!(
                    "{}\n",
                    serde_json::to_string_pretty(plan).unwrap_or_else(|_| "{}".to_string())
                );
                let _ = write_stdout_epipe_safe(&payload);
            } else {
                let mut lines = vec![format!(
                    "Slice plan: mode={} valid={} waves={} ready={} blocked={}",
                    plan.mode,
                    plan.valid,
                    plan.waves.len(),
                    plan.ready.len(),
                    plan.blocked.len()
                )];
                for w in &plan.waves {
                    let names: Vec<&str> = w.slices.iter().map(|s| s.run.as_str()).collect();
                    lines.push(format!("  Wave {}: {}", w.wave, names.join(", ")));
                }
                for f in &plan.findings {
                    lines.push(format!(
                        "  {}:{}: [{}] {}",
                        f.path, f.line, f.code, f.message
                    ));
                }
                let _ = write_stdout_epipe_safe(&format!("{}\n", lines.join("\n")));
            }
            return if plan.valid { 0 } else { 1 };
        }
    }
    if req.json {
        let payload = format!(
            "{}\n",
            serde_json::to_string(&view).unwrap_or_else(|_| "{}".to_string())
        );
        let _ = write_stdout_epipe_safe(&payload);
    } else {
        let mut lines = if req.files {
            format_files_lines(&view, req.all)
        } else {
            format_status_lines(&view, req.check)
        };
        if let Some(excluded) = view.sparse_excluded_paths {
            lines.extend(sparse_scope_note(
                excluded,
                "inventory covers the selected worktree",
            ));
            if req.files {
                lines.extend(
                    view.discovery_warnings
                        .iter()
                        .filter(|warning| warning.contains(SPARSE_PATH_GUIDANCE))
                        .cloned(),
                );
            }
        }
        for line in lines {
            if !write_stdout_epipe_safe(&format!("{line}\n")) {
                break;
            }
        }
    }
    view.check.as_ref().map(|c| c.exit_code).unwrap_or(0)
}

pub fn run_status(cwd: &Path, paths: &[String], changed: bool, json: bool) -> i32 {
    run_status_with_options(StatusRequest {
        cwd,
        paths,
        files: false,
        slices: false,
        changed,
        from: None,
        branch: false,
        all: false,
        check: false,
        json,
    })
}

#[cfg(test)]
mod instruction_freshness_tests {
    use super::*;
    use std::process::Command;

    fn init_git_repo(dir: &Path) {
        assert!(Command::new("git")
            .args(["init", "-q"])
            .current_dir(dir)
            .status()
            .unwrap()
            .success());
    }

    #[test]
    fn inspects_both_claude_and_agents_without_stopping_after_claude() {
        let tmp = tempfile::tempdir().unwrap();
        init_git_repo(tmp.path());

        // 1. Current CLAUDE.md + missing AGENTS.md -> reports AGENTS.md missing while preserving has_pdd_block=true.
        fs::write(tmp.path().join("CLAUDE.md"), format!("{PDD_BLOCK}\n")).unwrap();
        let view = inspect_status(tmp.path(), &[], false).unwrap();
        assert!(view.has_pdd_block());
        assert_eq!(view.instruction_file(), Some("CLAUDE.md"));
        assert_eq!(
            view.instruction_files(),
            &[
                StatusInstructionFile {
                    file: "CLAUDE.md".into(),
                    status: "current",
                    has_pdd_block: true,
                },
                StatusInstructionFile {
                    file: "AGENTS.md".into(),
                    status: "missing",
                    has_pdd_block: false,
                },
            ]
        );
        let text = format_status_text(&view);
        assert!(text.contains("Repo init: ready (CLAUDE.md)"), "{text}");
        assert!(text.contains("AGENTS.md missing"), "{text}");

        // 2. Current CLAUDE.md + outdated AGENTS.md -> reports AGENTS.md outdated accurately.
        fs::write(
            tmp.path().join("AGENTS.md"),
            "<!-- pdd:start -->\nOld block\n<!-- pdd:end -->\n",
        )
        .unwrap();
        let view2 = inspect_status(tmp.path(), &[], false).unwrap();
        assert!(view2.has_pdd_block());
        assert_eq!(view2.instruction_file(), Some("CLAUDE.md"));
        assert_eq!(view2.instruction_files()[0].status, "current");
        assert_eq!(view2.instruction_files()[1].status, "outdated");
        assert!(view2.instruction_files()[1].has_pdd_block);
        let text2 = format_status_text(&view2);
        assert!(text2.contains("AGENTS.md outdated"), "{text2}");

        // 3. Current CLAUDE.md + current AGENTS.md (with CRLF) -> both current, clean ready line.
        fs::write(
            tmp.path().join("AGENTS.md"),
            format!("# Rules\r\n\r\n{}\r\n", PDD_BLOCK.replace('\n', "\r\n")),
        )
        .unwrap();
        let view3 = inspect_status(tmp.path(), &[], false).unwrap();
        assert_eq!(view3.instruction_files()[0].status, "current");
        assert_eq!(view3.instruction_files()[1].status, "current");
        let text3 = format_status_text(&view3);
        assert!(text3.contains("Repo init: ready (CLAUDE.md)\n"), "{text3}");
        assert!(!text3.contains("outdated"), "{text3}");
        assert!(!text3.contains("missing"), "{text3}");

        // 4. Malformed AGENTS.md (including bare trailing CR on closing marker) -> malformed, no `run pdd init`.
        for malformed in [
            "<!-- pdd:start -->\nunclosed\n".to_string(),
            format!("{PDD_BLOCK}\r"),
        ] {
            fs::write(tmp.path().join("AGENTS.md"), &malformed).unwrap();
            let view4 = inspect_status(tmp.path(), &[], false).unwrap();
            assert_eq!(view4.instruction_files()[1].status, "malformed");
            assert!(!view4.instruction_files()[1].has_pdd_block);
            let text4 = format_status_text(&view4);
            assert!(
                text4.contains("AGENTS.md has malformed PDD markers (fix manually)"),
                "{text4}"
            );
            assert!(
                !text4.contains("run pdd init"),
                "malformed file must not recommend `run pdd init`: {text4}"
            );
        }

        // 5. Existing CLAUDE.md with no PDD block + current AGENTS.md -> "has no PDD block (run pdd init)".
        fs::write(tmp.path().join("CLAUDE.md"), "# Local notes only\n").unwrap();
        fs::write(tmp.path().join("AGENTS.md"), format!("{PDD_BLOCK}\n")).unwrap();
        let view_absent = inspect_status(tmp.path(), &[], false).unwrap();
        assert_eq!(view_absent.instruction_files()[0].status, "absent");
        let text_absent = format_status_text(&view_absent);
        assert!(
            text_absent.contains("CLAUDE.md has no PDD block (run pdd init)"),
            "{text_absent}"
        );
        assert!(!text_absent.contains("CLAUDE.md absent"), "{text_absent}");

        // 6. Symlink containment: in-repo `..notes/rules.md` is valid, outside-repo symlink is rejected without `run pdd init`.
        #[cfg(unix)]
        {
            fs::write(tmp.path().join("CLAUDE.md"), format!("{PDD_BLOCK}\n")).unwrap();
            let dotdot_dir = tmp.path().join("..notes");
            fs::create_dir_all(&dotdot_dir).unwrap();
            let in_repo_target = dotdot_dir.join("rules.md");
            fs::write(&in_repo_target, format!("{PDD_BLOCK}\n")).unwrap();
            fs::remove_file(tmp.path().join("AGENTS.md")).unwrap();
            std::os::unix::fs::symlink("..notes/rules.md", tmp.path().join("AGENTS.md")).unwrap();
            let view_in_repo = inspect_status(tmp.path(), &[], false).unwrap();
            assert_eq!(view_in_repo.instruction_files()[1].status, "current");
            assert!(view_in_repo.instruction_files()[1].has_pdd_block);

            let outside = tempfile::tempdir().unwrap();
            let secret = outside.path().join("AGENTS.md");
            fs::write(&secret, format!("{PDD_BLOCK}\n")).unwrap();
            fs::remove_file(tmp.path().join("AGENTS.md")).unwrap();
            std::os::unix::fs::symlink(&secret, tmp.path().join("AGENTS.md")).unwrap();
            let view5 = inspect_status(tmp.path(), &[], false).unwrap();
            assert_eq!(view5.instruction_files()[1].status, "outside_repo");
            assert!(!view5.instruction_files()[1].has_pdd_block);
            let text5 = format_status_text(&view5);
            assert!(
                text5.contains("AGENTS.md symlink points outside repo (fix manually)"),
                "{text5}"
            );
            assert!(
                !text5.contains("run pdd init"),
                "outside-repo symlink must not recommend `run pdd init`: {text5}"
            );
        }
    }
}
