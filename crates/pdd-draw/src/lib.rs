// Prompt: prompts/cli/prompt-draw.prompt.md

//! Pure-Rust V5.2 deterministic `<stem>.prompt.svg` card renderer.
//!
//! Zero LLM calls and byte-for-byte deterministic output. Migration uses local Git.

pub mod canvas;
pub mod layout;
pub mod markdown;
pub mod metrics;
pub mod model;
mod paths;
mod project_cards;
mod table;

pub use canvas::Theme;
pub use layout::{render_model, RenderOutput};
pub use model::{
    compact_type_pill, load_prompt, load_prompt_str, parse_world_str, CellKind, DrawError,
    LoadOutcome, PromptModel, StructuredTable, SubtitleSource, TableField, TypePill,
};

use paths::{canonicalize, join_normalized, normalize_lexical};
use project_cards::{with_card_link, ProjectCards, IGNORED_CARDS_WARNING};
use serde::Serialize;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SVG_SEQ: AtomicU64 = AtomicU64::new(0);

pub const SKIP_DIRS: &[&str] = &["fixtures", "node_modules", "target"];

/// True for a path under a hidden folder (`.pdd`, `.git`), a `fixtures` folder, or a build folder.
pub fn is_hidden_or_skipped_dir(path: &Path) -> bool {
    let Some(parent) = path.parent() else {
        return false;
    };
    for comp in parent.components() {
        if let Component::Normal(os) = comp {
            let name = os.to_string_lossy();
            if (name.starts_with('.') && name != "." && name != "..")
                || SKIP_DIRS.contains(&name.as_ref())
            {
                return true;
            }
        }
    }
    false
}

fn dir_name_skipped(name: &str) -> bool {
    (name.starts_with('.') && name != "." && name != "..") || SKIP_DIRS.contains(&name)
}

#[derive(Debug, Clone, Serialize)]
pub struct SkippedPath {
    pub path: PathBuf,
    pub reason: String,
}

#[derive(Debug, Clone)]
pub struct CollectResult {
    pub prompts: Vec<PathBuf>,
    pub skipped: Vec<SkippedPath>,
}

struct CollectedPrompt {
    path: PathBuf,
    rel_base: Option<PathBuf>,
}

struct DetailedCollect {
    prompts: Vec<CollectedPrompt>,
    walked_dirs: Vec<PathBuf>,
    skipped: Vec<SkippedPath>,
}

fn walk_with_suffix(dir: &Path, suffix: &str, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut items: Vec<_> = entries.flatten().collect();
    items.sort_by_key(|e| e.file_name());
    for entry in items {
        let Ok(ft) = entry.file_type() else {
            continue;
        };
        if ft.is_symlink() {
            continue;
        }
        let name = entry.file_name().to_string_lossy().into_owned();
        let p = entry.path();
        if ft.is_dir() {
            if !dir_name_skipped(&name) {
                walk_with_suffix(&p, suffix, out);
            }
        } else if ft.is_file() && name.ends_with(suffix) {
            out.push(normalize_lexical(&p));
        }
    }
}

fn collect_detailed(
    cwd: &Path,
    paths: &[PathBuf],
    project: Option<&ProjectCards>,
) -> Result<DetailedCollect, DrawError> {
    let norm_cwd = normalize_lexical(cwd);
    let mut prompts: Vec<CollectedPrompt> = Vec::new();
    let mut seen_prompts: HashSet<PathBuf> = HashSet::new();
    let mut walked_dirs: Vec<PathBuf> = Vec::new();
    let mut skipped = Vec::new();

    for raw in paths {
        let abs = join_normalized(&norm_cwd, raw);
        if !abs.exists() {
            return Err(DrawError {
                message: format!("path not found: {}", raw.display()),
            });
        }
        let abs = match project {
            Some(project) => project.resolve_target(abs),
            None => abs,
        };
        if abs.is_dir() {
            walked_dirs.push(abs.clone());
            let mut found = Vec::new();
            walk_with_suffix(&abs, ".prompt.md", &mut found);
            for p in found {
                if seen_prompts.insert(p.clone()) {
                    prompts.push(CollectedPrompt {
                        path: p,
                        rel_base: Some(abs.clone()),
                    });
                }
            }
        } else {
            let fname = abs
                .file_name()
                .map(|s| s.to_string_lossy().into_owned())
                .unwrap_or_default();
            let rel_for_hidden = if raw.is_relative() {
                Some(raw.as_path())
            } else {
                abs.strip_prefix(&norm_cwd).ok()
            };
            if !fname.ends_with(".prompt.md") {
                skipped.push(SkippedPath {
                    path: abs,
                    reason: "not a .prompt.md file".to_string(),
                });
            } else if rel_for_hidden.is_some_and(is_hidden_or_skipped_dir) {
                skipped.push(SkippedPath {
                    path: abs,
                    reason: "hidden, fixture or build folder".to_string(),
                });
            } else if seen_prompts.insert(abs.clone()) {
                let rel_base = abs.starts_with(&norm_cwd).then(|| norm_cwd.clone());
                prompts.push(CollectedPrompt {
                    path: abs,
                    rel_base,
                });
            }
        }
    }
    prompts.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(DetailedCollect {
        prompts,
        walked_dirs,
        skipped,
    })
}

pub fn collect_prompts(paths: &[PathBuf]) -> Result<CollectResult, DrawError> {
    let cwd = std::env::current_dir().map_err(|e| DrawError {
        message: format!("cannot resolve cwd: {e}"),
    })?;
    collect_prompts_in(&cwd, paths)
}

pub fn collect_prompts_in(cwd: &Path, paths: &[PathBuf]) -> Result<CollectResult, DrawError> {
    let detailed = collect_detailed(cwd, paths, None)?;
    Ok(CollectResult {
        prompts: detailed.prompts.into_iter().map(|p| p.path).collect(),
        skipped: detailed.skipped,
    })
}

fn svg_name_for(prompt_path: &Path) -> String {
    let fname = prompt_path
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    let stem = fname.strip_suffix(".prompt.md").unwrap_or(&fname);
    format!("{stem}.prompt.svg")
}

pub fn svg_path_for(prompt_path: &Path, out_dir: Option<&Path>) -> PathBuf {
    svg_path_for_relative(prompt_path, None, out_dir)
}

/// Compute the target `<stem>.prompt.svg` path. When `out_dir` is set, preserves the
/// relative directory hierarchy under `rel_base` (or `<part>/<stem>.prompt.svg` if external)
/// so same-stem prompts in different folders never overwrite each other.
pub fn svg_path_for_relative(
    prompt_path: &Path,
    rel_base: Option<&Path>,
    out_dir: Option<&Path>,
) -> PathBuf {
    let svg_name = svg_name_for(prompt_path);
    match out_dir {
        Some(dir) => {
            if let Some(base) = rel_base {
                if let Ok(rel) = prompt_path.strip_prefix(base) {
                    let rel_svg = match rel.parent() {
                        Some(p) if !p.as_os_str().is_empty() => p.join(&svg_name),
                        _ => PathBuf::from(&svg_name),
                    };
                    return join_normalized(dir, &rel_svg);
                }
            }
            if let Some(parent_name) = prompt_path.parent().and_then(|p| p.file_name()) {
                normalize_lexical(&dir.join(parent_name).join(&svg_name))
            } else {
                normalize_lexical(&dir.join(&svg_name))
            }
        }
        None => normalize_lexical(
            &prompt_path
                .parent()
                .unwrap_or_else(|| Path::new("."))
                .join(svg_name),
        ),
    }
}

/// Render a prompt file from disk. Returns `Ok(None)` when the prompt cleanly skips SVG generation
/// (no authoritative `<details>` I/O table or `prompt_svg: false`).
pub fn render_prompt_file(path: &Path, theme: Theme) -> Result<Option<RenderOutput>, DrawError> {
    match load_prompt(path)? {
        LoadOutcome::Skip(_) => Ok(None),
        LoadOutcome::Loaded(mut model) => Ok(Some(render_model(&mut model, theme))),
    }
}

/// Render prompt Markdown text in memory. Returns `Ok(None)` when skipped cleanly.
pub fn render_prompt_str(
    path_hint: &Path,
    markdown: &str,
    world: &HashMap<String, String>,
    theme: Theme,
) -> Result<Option<RenderOutput>, DrawError> {
    match load_prompt_str(path_hint, markdown, world)? {
        LoadOutcome::Skip(_) => Ok(None),
        LoadOutcome::Loaded(mut model) => Ok(Some(render_model(&mut model, theme))),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CardStatus {
    Written,
    Unchanged,
    Fresh,
    Stale,
    Missing,
    Orphan,
    Failed,
}

#[derive(Debug, Clone, Serialize)]
pub struct CardReport {
    pub prompt_path: PathBuf,
    pub svg_path: PathBuf,
    pub id: String,
    pub status: CardStatus,
    pub entries: usize,
    pub word: String,
    pub inputs: usize,
    pub outputs: usize,
    pub merged: usize,
    pub inline: usize,
    pub crossings: usize,
    pub deps: [usize; 4],
    pub width: i64,
    pub height: i64,
    pub bytes: usize,
    pub problems: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DrawReport {
    pub ok: bool,
    pub check: bool,
    pub cards: Vec<CardReport>,
    pub skipped: Vec<SkippedPath>,
    pub written: usize,
    pub unchanged: usize,
    pub fresh: usize,
    pub stale: usize,
    pub missing: usize,
    pub orphan: usize,
    pub failed: usize,
    pub warnings: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct DrawOptions {
    pub check: bool,
    pub theme: Theme,
    pub out_dir: Option<PathBuf>,
}

impl Default for DrawOptions {
    fn default() -> Self {
        Self {
            check: false,
            theme: Theme::Auto,
            out_dir: None,
        }
    }
}

/// Render or check all prompts under `paths`.
///
/// - Rejects `--out-dir` output path collisions before writing any file.
/// - Detects orphan `<stem>.prompt.svg` files when a prompt's I/O table is removed or a prompt is deleted.
/// - In `--check` mode, writes nothing and verifies layout validity, on-disk freshness, and absence of orphans.
pub fn draw_paths(paths: &[PathBuf], opts: &DrawOptions) -> Result<DrawReport, DrawError> {
    let cwd = std::env::current_dir().map_err(|e| DrawError {
        message: format!("cannot resolve cwd: {e}"),
    })?;
    draw_paths_in(&cwd, paths, opts)
}

fn check_no_symlink_segment(path: &Path, must_be_dir: bool) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "refusing symlink SVG output path: {}",
                    path.display()
                ));
            }
            if must_be_dir {
                if !meta.file_type().is_dir() {
                    return Err(format!(
                        "refusing non-directory parent for SVG output: {}",
                        path.display()
                    ));
                }
            } else if !meta.file_type().is_file() {
                return Err(format!(
                    "refusing non-regular SVG output path: {}",
                    path.display()
                ));
            }
            Ok(())
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("cannot inspect SVG path {}: {e}", path.display())),
    }
}

fn check_relative_segments(base: &Path, rel: &Path, leaf_is_dir: bool) -> Result<(), String> {
    let mut cur = base.to_path_buf();
    let comps: Vec<_> = rel.components().collect();
    for (idx, comp) in comps.iter().enumerate() {
        cur.push(comp);
        let is_last = idx + 1 == comps.len();
        check_no_symlink_segment(&cur, !is_last || leaf_is_dir)?;
    }
    Ok(())
}

fn validate_svg_output_path(
    out_svg: &Path,
    out_dir: Option<&Path>,
    rel_base: Option<&Path>,
    norm_cwd: &Path,
) -> Result<(), String> {
    if let Some(dir) = out_dir {
        if let Ok(rel_dir) = dir.strip_prefix(norm_cwd) {
            check_relative_segments(norm_cwd, rel_dir, true)?;
        } else {
            check_no_symlink_segment(dir, true)?;
        }
        if let Ok(rel) = out_svg.strip_prefix(dir) {
            return check_relative_segments(dir, rel, false);
        }
    } else if let Ok(rel) = out_svg.strip_prefix(norm_cwd) {
        return check_relative_segments(norm_cwd, rel, false);
    } else if let Some(base) = rel_base {
        check_no_symlink_segment(base, true)?;
        if let Ok(rel) = out_svg.strip_prefix(base) {
            return check_relative_segments(base, rel, false);
        }
    }
    if let Some(parent) = out_svg.parent() {
        check_no_symlink_segment(parent, true)?;
    }
    check_no_symlink_segment(out_svg, false)
}

fn create_dirs_no_symlink(base: &Path, rel_parent: &Path) -> Result<(), String> {
    let mut cur = base.to_path_buf();
    for comp in rel_parent.components() {
        cur.push(comp);
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(format!(
                        "refusing symlink SVG output directory: {}",
                        cur.display()
                    ));
                }
                if !meta.file_type().is_dir() {
                    return Err(format!(
                        "refusing non-directory parent for SVG output: {}",
                        cur.display()
                    ));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                fs::create_dir(&cur)
                    .map_err(|err| format!("{}: cannot create output dir: {err}", cur.display()))?;
            }
            Err(e) => {
                return Err(format!(
                    "cannot inspect SVG output dir {}: {e}",
                    cur.display()
                ));
            }
        }
    }
    Ok(())
}

fn ensure_safe_parent_dirs(
    out_svg: &Path,
    out_dir: Option<&Path>,
    rel_base: Option<&Path>,
    norm_cwd: &Path,
) -> Result<(), String> {
    let Some(parent) = out_svg.parent() else {
        return Ok(());
    };
    if let Some(dir) = out_dir {
        if let Ok(rel_parent) = parent.strip_prefix(norm_cwd) {
            return create_dirs_no_symlink(norm_cwd, rel_parent);
        }
        check_no_symlink_segment(dir, true)?;
        if fs::symlink_metadata(dir).is_err() {
            fs::create_dir_all(dir)
                .map_err(|e| format!("{}: cannot create output dir: {e}", dir.display()))?;
        }
        check_no_symlink_segment(dir, true)?;
        if let Ok(rel_parent) = parent.strip_prefix(dir) {
            return create_dirs_no_symlink(dir, rel_parent);
        }
    } else if let Ok(rel_parent) = parent.strip_prefix(norm_cwd) {
        return create_dirs_no_symlink(norm_cwd, rel_parent);
    } else if let Some(base) = rel_base {
        if let Ok(rel_parent) = parent.strip_prefix(base) {
            return create_dirs_no_symlink(base, rel_parent);
        }
    }
    check_no_symlink_segment(parent, true)?;
    fs::create_dir_all(parent)
        .map_err(|e| format!("{}: cannot create output dir: {e}", parent.display()))?;
    check_no_symlink_segment(parent, true)
}

fn write_file_safely(
    out_svg: &Path,
    out_dir: Option<&Path>,
    rel_base: Option<&Path>,
    norm_cwd: &Path,
    content: &str,
) -> Result<(), String> {
    validate_svg_output_path(out_svg, out_dir, rel_base, norm_cwd)?;
    ensure_safe_parent_dirs(out_svg, out_dir, rel_base, norm_cwd)?;

    let parent = out_svg.parent().unwrap_or_else(|| Path::new("."));
    let stem = out_svg
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|| "card.prompt.svg".to_string());
    let pid = std::process::id();

    let (tmp_path, mut file) = (0..16)
        .find_map(|_| {
            let seq = TMP_SVG_SEQ.fetch_add(1, Ordering::Relaxed);
            let candidate = parent.join(format!(".{stem}.{pid}.{seq}.tmp"));
            match OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&candidate)
            {
                Ok(f) => Some(Ok((candidate, f))),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => None,
                Err(e) => Some(Err(format!(
                    "{}: cannot create temporary SVG file: {e}",
                    out_svg.display()
                ))),
            }
        })
        .unwrap_or_else(|| {
            Err(format!(
                "{}: could not allocate unique temporary SVG file",
                out_svg.display()
            ))
        })?;

    let result = (|| -> Result<(), String> {
        if out_svg.extension().is_some_and(|ext| ext == "md") {
            let metadata = fs::metadata(out_svg)
                .map_err(|e| format!("cannot read prompt permissions: {e}"))?;
            file.set_permissions(metadata.permissions())
                .map_err(|e| format!("cannot preserve prompt permissions: {e}"))?;
        }
        file.write_all(content.as_bytes())
            .map_err(|e| format!("{}: cannot write SVG: {e}", out_svg.display()))?;
        file.flush()
            .map_err(|e| format!("{}: cannot flush SVG: {e}", out_svg.display()))?;
        drop(file);
        // Re-verify immediately before atomic replace so a symlink target is never followed.
        validate_svg_output_path(out_svg, out_dir, rel_base, norm_cwd)?;
        fs::rename(&tmp_path, out_svg)
            .map_err(|e| format!("{}: cannot replace SVG: {e}", out_svg.display()))?;
        Ok(())
    })();

    if result.is_err() {
        let _ = fs::remove_file(&tmp_path);
    }
    result
}

pub fn draw_paths_in(
    cwd: &Path,
    paths: &[PathBuf],
    opts: &DrawOptions,
) -> Result<DrawReport, DrawError> {
    let norm_cwd = if opts.out_dir.is_none() {
        canonicalize(cwd).unwrap_or_else(|_| normalize_lexical(cwd))
    } else {
        normalize_lexical(cwd)
    };
    let project = opts.out_dir.is_none().then(|| ProjectCards::new(&norm_cwd));
    let default_targets = [project
        .as_ref()
        .map_or(norm_cwd.clone(), |p| p.root.clone())];
    let targets = if paths.is_empty() {
        &default_targets
    } else {
        paths
    };
    let collected = collect_detailed(&norm_cwd, targets, project.as_ref())?;
    let norm_out_dir = opts
        .out_dir
        .as_ref()
        .map(|dir| join_normalized(&norm_cwd, dir));

    // Plan all prompt -> SVG mappings up front and fail closed on any collision before writing.
    let mut planned = Vec::with_capacity(collected.prompts.len());
    let mut out_owners: HashMap<PathBuf, PathBuf> = HashMap::new();
    for item in collected.prompts {
        let mapped = project
            .as_ref()
            .and_then(|project| project.path_for(&item.path));
        let mapped_project = mapped.as_ref().and(project.as_ref());
        let out_svg = mapped.unwrap_or_else(|| {
            svg_path_for_relative(
                &item.path,
                item.rel_base.as_deref(),
                norm_out_dir.as_deref(),
            )
        });
        if let Some(prev) = out_owners.insert(out_svg.clone(), item.path.clone()) {
            return Err(DrawError {
                message: format!(
                    "output path collision: {} and {} both map to {}",
                    prev.display(),
                    item.path.display(),
                    out_svg.display()
                ),
            });
        }
        planned.push((item.path, out_svg, item.rel_base, mapped_project));
    }

    let mut skipped = collected.skipped;
    let mut cards = Vec::new();
    let mut active_svgs: HashSet<PathBuf> = HashSet::new();
    let mut reported_orphans: HashSet<PathBuf> = HashSet::new();
    let mut written = 0usize;
    let mut unchanged = 0usize;
    let mut fresh = 0usize;
    let mut stale = 0usize;
    let mut missing = 0usize;
    let mut orphan = 0usize;
    let mut failed = 0usize;

    for (prompt_path, out_svg, rel_base, mapped_project) in planned {
        match load_prompt(&prompt_path) {
            Ok(LoadOutcome::Skip(reason)) => {
                if out_svg.is_file() {
                    orphan += 1;
                    reported_orphans.insert(out_svg.clone());
                    cards.push(CardReport {
                        prompt_path,
                        svg_path: out_svg.clone(),
                        id: String::new(),
                        status: CardStatus::Orphan,
                        entries: 0,
                        word: String::new(),
                        inputs: 0,
                        outputs: 0,
                        merged: 0,
                        inline: 0,
                        crossings: 0,
                        deps: [0; 4],
                        width: 0,
                        height: 0,
                        bytes: 0,
                        problems: vec![format!(
                            "orphan card: prompt skipped ({reason}) but {} still exists on disk",
                            out_svg.display()
                        )],
                    });
                } else {
                    skipped.push(SkippedPath {
                        path: prompt_path,
                        reason,
                    });
                }
            }
            Err(err) => {
                failed += 1;
                active_svgs.insert(out_svg.clone());
                cards.push(CardReport {
                    prompt_path,
                    svg_path: out_svg,
                    id: String::new(),
                    status: CardStatus::Failed,
                    entries: 0,
                    word: String::new(),
                    inputs: 0,
                    outputs: 0,
                    merged: 0,
                    inline: 0,
                    crossings: 0,
                    deps: [0; 4],
                    width: 0,
                    height: 0,
                    bytes: 0,
                    problems: vec![err.message],
                });
            }
            Ok(LoadOutcome::Loaded(mut model)) => {
                active_svgs.insert(out_svg.clone());
                let r = render_model(&mut model, opts.theme);
                let mut problems = r.problems;
                let safe_root = mapped_project.map_or(norm_cwd.as_path(), |project| &project.root);
                let status = if problems.is_empty() {
                    match update_card(
                        &prompt_path,
                        &out_svg,
                        &r.svg,
                        &r.id,
                        opts,
                        mapped_project,
                        norm_out_dir.as_deref(),
                        rel_base.as_deref(),
                        safe_root,
                    ) {
                        Ok(status) => status,
                        Err(problem) => {
                            problems.push(problem);
                            CardStatus::Failed
                        }
                    }
                } else {
                    CardStatus::Failed
                };
                match status {
                    CardStatus::Failed => failed += 1,
                    CardStatus::Fresh => fresh += 1,
                    CardStatus::Stale => stale += 1,
                    CardStatus::Missing => missing += 1,
                    CardStatus::Written => written += 1,
                    CardStatus::Unchanged => unchanged += 1,
                    CardStatus::Orphan => orphan += 1,
                }
                cards.push(CardReport {
                    prompt_path,
                    svg_path: out_svg,
                    id: r.id,
                    status,
                    entries: r.entries,
                    word: r.word,
                    inputs: r.inputs,
                    outputs: r.outputs,
                    merged: r.merged,
                    inline: r.inline,
                    crossings: r.crossings,
                    deps: r.deps,
                    width: r.width,
                    height: r.height,
                    bytes: r.bytes,
                    problems,
                });
            }
        }
    }

    // Detect dangling *.prompt.svg files in walked directories (or --out-dir) with no active prompt.
    let mut existing_svgs: BTreeSet<PathBuf> = BTreeSet::new();
    match norm_out_dir.as_deref() {
        Some(dir) if dir.is_dir() => {
            let mut found = Vec::new();
            walk_with_suffix(dir, ".prompt.svg", &mut found);
            existing_svgs.extend(found);
        }
        None => {
            for dir in &collected.walked_dirs {
                if project
                    .as_ref()
                    .is_some_and(|project| dir.starts_with(&project.root))
                {
                    continue;
                }
                let mut found = Vec::new();
                walk_with_suffix(dir, ".prompt.svg", &mut found);
                existing_svgs.extend(found);
            }
        }
        _ => {}
    }
    if let Some(project) = project.as_ref().filter(|project| {
        !collected.walked_dirs.is_empty()
            && check_relative_segments(&project.root, Path::new(".pdd/cards"), true).is_ok()
    }) {
        let mut mapped = Vec::new();
        walk_with_suffix(&project.dir, ".prompt.svg", &mut mapped);
        existing_svgs.extend(
            mapped
                .into_iter()
                .filter(|card| project.orphan_in_scope(card, &collected.walked_dirs)),
        );
    }
    for svg in existing_svgs {
        if active_svgs.contains(&svg) || reported_orphans.contains(&svg) {
            continue;
        }
        orphan += 1;
        cards.push(CardReport {
            prompt_path: PathBuf::new(),
            svg_path: svg.clone(),
            id: String::new(),
            status: CardStatus::Orphan,
            entries: 0,
            word: String::new(),
            inputs: 0,
            outputs: 0,
            merged: 0,
            inline: 0,
            crossings: 0,
            deps: [0; 4],
            width: 0,
            height: 0,
            bytes: 0,
            problems: vec![format!(
                "orphan card: {} has no matching prompt with an I/O table",
                svg.display()
            )],
        });
    }

    let ok = failed == 0 && orphan == 0 && (!opts.check || (stale == 0 && missing == 0));
    let warnings = if !opts.check && project.is_some_and(|p| p.contains_ignored_card(&cards)) {
        vec![IGNORED_CARDS_WARNING.to_string()]
    } else {
        Vec::new()
    };
    Ok(DrawReport {
        ok,
        check: opts.check,
        cards,
        skipped,
        written,
        unchanged,
        fresh,
        stale,
        missing,
        orphan,
        failed,
        warnings,
    })
}

#[allow(clippy::too_many_arguments)]
fn update_card(
    prompt: &Path,
    card: &Path,
    svg: &str,
    id: &str,
    opts: &DrawOptions,
    project: Option<&ProjectCards>,
    out_dir: Option<&Path>,
    rel_base: Option<&Path>,
    root: &Path,
) -> Result<CardStatus, String> {
    validate_svg_output_path(card, out_dir, rel_base, root)?;
    let read = |path: &Path| {
        fs::read_to_string(path).map_err(|err| format!("cannot read {}: {err}", path.display()))
    };
    let legacy = if let Some(project) = project {
        validate_svg_output_path(prompt, None, rel_base, root)?;
        let legacy = project.legacy_path(prompt);
        validate_svg_output_path(&legacy, None, rel_base, root)?;
        let current = read(prompt)?;
        let updated = with_card_link(&current, prompt, card, root, id).map_err(|e| e.message)?;
        let changed = current != updated;
        Some((project, legacy, current, updated, changed))
    } else {
        None
    };
    let disk = match fs::read(card) {
        Ok(text) => Some(text),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => None,
        Err(err) => return Err(format!("cannot read {}: {err}", card.display())),
    };
    if opts.check {
        return Ok(match disk {
            None => CardStatus::Missing,
            Some(bytes)
                if !std::str::from_utf8(&bytes).is_ok_and(|text| normalize_lf(text) == svg) =>
            {
                CardStatus::Stale
            }
            Some(_)
                if legacy
                    .as_ref()
                    .is_some_and(|(_, path, _, _, changed)| *changed || path.is_file()) =>
            {
                CardStatus::Stale
            }
            Some(_) => CardStatus::Fresh,
        });
    }

    let mut changed = false;
    let mut git_moved = false;
    let mut existing = disk;
    if let Some((project, path, _, _, _)) = &legacy {
        if path.is_file() && existing.is_none() {
            ensure_safe_parent_dirs(card, out_dir, rel_base, root)?;
            git_moved = project.move_sibling(path, card)?;
            existing = Some(
                fs::read(card).map_err(|err| format!("cannot read {}: {err}", card.display()))?,
            );
            changed = true;
        }
    }
    if existing.as_deref() != Some(svg.as_bytes()) {
        write_file_safely(card, out_dir, rel_base, root, svg)?;
        changed = true;
    }
    if let Some((project, path, current, updated, link_changed)) = legacy {
        if git_moved {
            project.stage_card(card)?;
        }
        if link_changed {
            if read(prompt)? != current {
                return Err(format!("prompt changed during draw: {}", prompt.display()));
            }
            write_file_safely(prompt, None, rel_base, root, &updated)?;
            changed = true;
        }
        if path.is_file() {
            project.remove_sibling(&path)?;
            changed = true;
        }
    }
    Ok(if changed {
        CardStatus::Written
    } else {
        CardStatus::Unchanged
    })
}

fn normalize_lf(text: &str) -> std::borrow::Cow<'_, str> {
    if text.contains('\r') {
        std::borrow::Cow::Owned(text.replace("\r\n", "\n"))
    } else {
        std::borrow::Cow::Borrowed(text)
    }
}

#[cfg(test)]
mod crlf_tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn draw_check_treats_crlf_svg_as_fresh_while_draw_writes_lf() {
        let tmp = tempdir().unwrap();
        let prompt_dir = tmp.path().join("prompts");
        fs::create_dir_all(&prompt_dir).unwrap();
        let prompt = prompt_dir.join("greet.prompt.md");
        fs::write(
            &prompt,
            concat!(
                "# Greet\n\n",
                "Greets a person by name.\n\n",
                "![Inputs, outputs and dependencies of greet](greet.prompt.svg)\n\n",
                "<details>\n",
                "<summary>Inputs, outputs &amp; dependencies</summary>\n\n",
                "## Operations\n\n",
                "| Operation | Takes | Returns | Calls |\n",
                "|---|---|---|---|\n",
                "| `greet` | `name` | `greeting` | — |\n\n",
                "</details>\n",
            ),
        )
        .unwrap();

        let write_opts = DrawOptions {
            check: false,
            ..DrawOptions::default()
        };
        let wrote =
            draw_paths_in(tmp.path(), std::slice::from_ref(&prompt_dir), &write_opts).unwrap();
        assert!(wrote.ok && wrote.written == 1, "{wrote:?}");

        let svg_path = tmp.path().join(".pdd/cards/greet.prompt.svg");
        let lf_svg = fs::read_to_string(&svg_path).unwrap();
        assert!(!lf_svg.contains("\r\n"), "written SVG must use LF");

        // Convert to Windows CRLF on disk and verify --check treats it as fresh.
        let crlf_svg = lf_svg.replace('\n', "\r\n");
        assert!(crlf_svg.contains("\r\n"));
        fs::write(&svg_path, &crlf_svg).unwrap();

        let check_opts = DrawOptions {
            check: true,
            ..DrawOptions::default()
        };
        let checked = draw_paths_in(tmp.path(), &[prompt_dir], &check_opts).unwrap();
        assert!(
            checked.ok && checked.fresh == 1 && checked.stale == 0,
            "CRLF SVG should be fresh under --check: {checked:?}"
        );
    }
}
