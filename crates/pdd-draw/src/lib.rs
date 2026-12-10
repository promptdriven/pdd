//! Pure-Rust V5.2 deterministic `<stem>.prompt.svg` card renderer.
//!
//! Zero LLM calls, zero external binaries, byte-for-byte deterministic output.

pub mod canvas;
pub mod layout;
pub mod markdown;
pub mod metrics;
pub mod model;

pub use canvas::Theme;
pub use layout::{render_model, RenderOutput};
pub use model::{
    load_prompt, load_prompt_str, parse_world_str, DrawError, LoadOutcome, PromptModel,
};

use serde::Serialize;
use std::collections::HashMap;
use std::fs;
use std::path::{Component, Path, PathBuf};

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

fn walk_prompts(dir: &Path, out: &mut Vec<PathBuf>) {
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
                walk_prompts(&p, out);
            }
        } else if ft.is_file() && name.ends_with(".prompt.md") {
            out.push(p);
        }
    }
}

pub fn collect_prompts(paths: &[PathBuf]) -> Result<CollectResult, DrawError> {
    let cwd = std::env::current_dir().map_err(|e| DrawError {
        message: format!("cannot resolve cwd: {e}"),
    })?;
    collect_prompts_in(&cwd, paths)
}

pub fn collect_prompts_in(cwd: &Path, paths: &[PathBuf]) -> Result<CollectResult, DrawError> {
    let mut out = Vec::new();
    let mut skipped = Vec::new();
    for raw in paths {
        let abs = if raw.is_absolute() {
            raw.clone()
        } else {
            cwd.join(raw)
        };
        if !abs.exists() {
            return Err(DrawError {
                message: format!("path not found: {}", raw.display()),
            });
        }
        if abs.is_dir() {
            walk_prompts(&abs, &mut out);
        } else {
            let fname = abs
                .file_name()
                .map(|s| s.to_string_lossy().into_owned())
                .unwrap_or_default();
            let rel_for_hidden = if raw.is_relative() {
                Some(raw.as_path())
            } else {
                abs.strip_prefix(cwd).ok()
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
            } else {
                out.push(abs);
            }
        }
    }
    out.sort();
    out.dedup();
    Ok(CollectResult {
        prompts: out,
        skipped,
    })
}

pub fn svg_path_for(prompt_path: &Path, out_dir: Option<&Path>) -> PathBuf {
    let fname = prompt_path
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    let stem = fname.strip_suffix(".prompt.md").unwrap_or(&fname);
    let svg_name = format!("{stem}.prompt.svg");
    match out_dir {
        Some(dir) => dir.join(svg_name),
        None => prompt_path
            .parent()
            .unwrap_or_else(|| Path::new("."))
            .join(svg_name),
    }
}

/// Render a prompt file from disk. Returns `Ok(None)` when the prompt cleanly skips SVG generation
/// (no `Takes`/`Returns` table or `prompt_svg: false`).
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
    pub failed: usize,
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
/// In `--check` mode, writes nothing and verifies both SVG layout validity and on-disk freshness
/// (missing or stale `<stem>.prompt.svg` sets `ok = false`).
pub fn draw_paths(paths: &[PathBuf], opts: &DrawOptions) -> Result<DrawReport, DrawError> {
    let cwd = std::env::current_dir().map_err(|e| DrawError {
        message: format!("cannot resolve cwd: {e}"),
    })?;
    draw_paths_in(&cwd, paths, opts)
}

pub fn draw_paths_in(
    cwd: &Path,
    paths: &[PathBuf],
    opts: &DrawOptions,
) -> Result<DrawReport, DrawError> {
    let collected = collect_prompts_in(cwd, paths)?;
    let mut skipped = collected.skipped;
    let mut cards = Vec::new();
    let mut written = 0usize;
    let mut unchanged = 0usize;
    let mut fresh = 0usize;
    let mut stale = 0usize;
    let mut missing = 0usize;
    let mut failed = 0usize;

    if !opts.check {
        if let Some(ref dir) = opts.out_dir {
            fs::create_dir_all(dir).map_err(|e| DrawError {
                message: format!("{}: cannot create output dir: {e}", dir.display()),
            })?;
        }
    }

    for prompt_path in collected.prompts {
        let out_svg = svg_path_for(&prompt_path, opts.out_dir.as_deref());
        match load_prompt(&prompt_path) {
            Ok(LoadOutcome::Skip(reason)) => {
                skipped.push(SkippedPath {
                    path: prompt_path,
                    reason,
                });
            }
            Err(err) => {
                failed += 1;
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
                    height: 0,
                    bytes: 0,
                    problems: vec![err.message],
                });
            }
            Ok(LoadOutcome::Loaded(mut model)) => {
                let r = render_model(&mut model, opts.theme);
                let status = if !r.problems.is_empty() {
                    failed += 1;
                    CardStatus::Failed
                } else if opts.check {
                    match fs::read_to_string(&out_svg) {
                        Ok(disk) if disk == r.svg => {
                            fresh += 1;
                            CardStatus::Fresh
                        }
                        Ok(_) => {
                            stale += 1;
                            CardStatus::Stale
                        }
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                            missing += 1;
                            CardStatus::Missing
                        }
                        Err(e) => {
                            failed += 1;
                            cards.push(CardReport {
                                prompt_path,
                                svg_path: out_svg,
                                id: r.id,
                                status: CardStatus::Failed,
                                entries: r.entries,
                                word: r.word,
                                inputs: r.inputs,
                                outputs: r.outputs,
                                merged: r.merged,
                                inline: r.inline,
                                crossings: r.crossings,
                                deps: r.deps,
                                height: r.height,
                                bytes: r.bytes,
                                problems: vec![format!("cannot read SVG: {e}")],
                            });
                            continue;
                        }
                    }
                } else {
                    let same = fs::read_to_string(&out_svg)
                        .ok()
                        .is_some_and(|disk| disk == r.svg);
                    if same {
                        unchanged += 1;
                        CardStatus::Unchanged
                    } else {
                        fs::write(&out_svg, &r.svg).map_err(|e| DrawError {
                            message: format!("{}: cannot write SVG: {e}", out_svg.display()),
                        })?;
                        written += 1;
                        CardStatus::Written
                    }
                };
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
                    height: r.height,
                    bytes: r.bytes,
                    problems: r.problems,
                });
            }
        }
    }

    let ok = failed == 0 && (!opts.check || (stale == 0 && missing == 0));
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
        failed,
    })
}
