// Prompt: prompts/cli/svg-layout.prompt.md

pub mod screen_compare;
pub mod screen_snapshot_js;
mod svg_appearance;
pub mod svg_xml;

use crate::ui::svg_xml::{classify_svg_error_code, safe_read, validate_svg_xml_with_location};
use pdd_core::discovery::markdown_refs::{appearance_path_candidates, appearance_references};
use pdd_core::workspace::{load_workspace_policy, WorkspacePolicy};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;

#[derive(Debug, Clone)]
pub struct SvgLayoutFinding {
    file_path: String,
    line: usize,
    order: usize,
    code: String,
    category: String,
    default_severity: String,
    detail: String,
    fix: String,
}

impl SvgLayoutFinding {
    #[allow(clippy::too_many_arguments)]
    fn new(
        file_path: impl Into<String>,
        line: usize,
        order: usize,
        code: impl Into<String>,
        category: impl Into<String>,
        default_severity: impl Into<String>,
        detail: impl Into<String>,
        fix: impl Into<String>,
    ) -> Self {
        Self {
            file_path: file_path.into(),
            line,
            order,
            code: code.into(),
            category: category.into(),
            default_severity: default_severity.into(),
            detail: detail.into(),
            fix: fix.into(),
        }
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn detail(&self) -> &str {
        &self.detail
    }

    #[allow(clippy::type_complexity)]
    pub fn into_parts(self) -> (String, usize, usize, String, String, String, String, String) {
        (
            self.file_path,
            self.line,
            self.order,
            self.code,
            self.category,
            self.default_severity,
            self.detail,
            self.fix,
        )
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SvgLayoutStats {
    pub drawings: usize,
}

#[derive(Debug, Clone)]
pub struct SvgLayoutRequest<'a> {
    pub root: &'a Path,
    pub files: &'a [String],
    pub prompt_paths: Option<&'a [String]>,
    pub skip_missing_drawing: bool,
}

#[derive(Debug, Clone)]
enum DrawingCheck {
    Ok,
    Err {
        missing_or_case: bool,
        code: &'static str,
        line: usize,
        part: String,
        message: String,
    },
}

impl DrawingCheck {
    fn from_source(source: Result<String, String>) -> Self {
        match source {
            Ok(raw) => match validate_svg_xml_with_location(&raw) {
                Ok(_) => Self::Ok,
                Err((part, message, line)) => Self::Err {
                    missing_or_case: false,
                    code: classify_svg_error_code(part, &message),
                    line,
                    part: part.to_string(),
                    message,
                },
            },
            Err(message) => Self::Err {
                missing_or_case: ["No such file", "not found", "os error 2", "ENOENT"]
                    .iter()
                    .any(|needle| message.contains(needle)),
                code: "svg-invalid-xml",
                line: 1,
                part: "drawing".to_string(),
                message,
            },
        }
    }
}

pub fn collect_svg_layout_findings(
    req: &SvgLayoutRequest<'_>,
    read_cache: Option<&HashMap<String, Option<String>>>,
    stats_out: Option<&mut SvgLayoutStats>,
) -> Vec<SvgLayoutFinding> {
    collect_svg_layout_findings_with_drawings(req, &[], read_cache, stats_out)
}

pub(crate) fn collect_svg_layout_findings_with_drawings(
    req: &SvgLayoutRequest<'_>,
    drawing_paths: &[String],
    read_cache: Option<&HashMap<String, Option<String>>>,
    stats_out: Option<&mut SvgLayoutStats>,
) -> Vec<SvgLayoutFinding> {
    let Ok(policy) = load_workspace_policy(req.root) else {
        return Vec::new();
    };
    let allowed_files: Vec<String> = req
        .files
        .iter()
        .filter(|p| policy.allows(p))
        .cloned()
        .collect();
    let allowed_set: HashSet<String> = allowed_files.iter().cloned().collect();
    let mut lower_allowed: HashMap<String, String> = HashMap::new();
    for f in &allowed_files {
        lower_allowed
            .entry(f.to_ascii_lowercase())
            .or_insert_with(|| f.clone());
    }

    let mut local_cache: HashMap<String, Result<String, String>> = HashMap::new();
    let mut read_repo_file = |rel: &str, pol: &WorkspacePolicy| -> Result<String, String> {
        if let Some(cached) = local_cache.get(rel) {
            return cached.clone();
        }
        if let Some(ext) = read_cache {
            if let Some(Some(text)) = ext.get(rel) {
                local_cache.insert(rel.to_string(), Ok(text.clone()));
                return Ok(text.clone());
            }
        }
        let res = safe_read(req.root, rel, Some(pol));
        local_cache.insert(rel.to_string(), res.clone());
        res
    };

    let mut validated_drawings: BTreeSet<String> = BTreeSet::new();
    let mut reported_drawings = HashSet::new();
    let mut check_cache: HashMap<String, DrawingCheck> = HashMap::new();
    let mut findings: Vec<SvgLayoutFinding> = Vec::new();

    let target_prompts: Vec<String> = match req.prompt_paths {
        Some(list) => list
            .iter()
            .cloned()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        None => allowed_files
            .iter()
            .filter(|p| p.ends_with(".prompt.md"))
            .cloned()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
    };

    let excluded = |path: &str| {
        pdd_core::graph::facts::is_fixture_dir(path) || path.split('/').any(|part| part == ".pdd")
    };
    for prompt in &target_prompts {
        let Ok(raw_prompt) = read_repo_file(prompt, &policy) else {
            continue;
        };
        let names_svg = raw_prompt.to_ascii_lowercase().contains(".ui.svg");
        if !names_svg && !raw_prompt.contains('%') {
            continue;
        }
        let mut resolved_by_drawing: BTreeMap<String, usize> = BTreeMap::new();
        for (raw_link, line_no) in appearance_references(&raw_prompt) {
            if raw_link.to_ascii_lowercase().ends_with(".ui.svg") {
                let [relative, rooted] = appearance_path_candidates(&raw_link, prompt);
                let drawing = if !allowed_set.contains(&relative) && allowed_set.contains(&rooted) {
                    rooted
                } else {
                    relative
                };
                let first = resolved_by_drawing.entry(drawing).or_insert(line_no);
                *first = (*first).min(line_no);
            }
        }

        if !names_svg && resolved_by_drawing.is_empty() {
            continue;
        }
        for (drawing, line_no) in resolved_by_drawing {
            if excluded(&drawing) {
                continue;
            }
            let in_repo = !drawing.is_empty() && drawing != ".." && !drawing.starts_with("../");
            if in_repo {
                validated_drawings.insert(drawing.clone());
            }

            let checked = if let Some(c) = check_cache.get(&drawing) {
                c.clone()
            } else {
                let res = if !allowed_set.is_empty() && !allowed_set.contains(&drawing) {
                    if let Some(ci) = lower_allowed.get(&drawing.to_ascii_lowercase()) {
                        if ci != &drawing {
                            DrawingCheck::Err {
                                missing_or_case: true,
                                code: "svg-invalid-xml",
                                line: 1,
                                part: "drawing".to_string(),
                                message: format!(
                                    "case mismatch: linked as \"{drawing}\" but Git-visible file is \"{ci}\" (fails on case-sensitive Linux CI)"
                                ),
                            }
                        } else {
                            DrawingCheck::Ok
                        }
                    } else {
                        DrawingCheck::from_source(read_repo_file(&drawing, &policy))
                    }
                } else {
                    DrawingCheck::from_source(read_repo_file(&drawing, &policy))
                };
                check_cache.insert(drawing.clone(), res.clone());
                res
            };

            if let DrawingCheck::Err {
                missing_or_case,
                code,
                line,
                part,
                message,
            } = checked
            {
                if req.skip_missing_drawing && missing_or_case {
                    continue;
                }
                let target_path = if in_repo && !missing_or_case {
                    drawing.as_str()
                } else {
                    prompt.as_str()
                };
                if target_path == drawing && !reported_drawings.insert(drawing.clone()) {
                    continue;
                }
                let target_line = if target_path == prompt.as_str() {
                    line_no
                } else {
                    line
                };
                findings.push(drawing_finding(
                    target_path,
                    target_line,
                    code,
                    &drawing,
                    format!("SVG layout {prompt} -> {drawing}: {part}: {message}"),
                ));
            }
        }
    }

    for drawing in drawing_paths {
        if excluded(drawing)
            || !allowed_set.contains(drawing)
            || !validated_drawings.insert(drawing.clone())
        {
            continue;
        }
        if let DrawingCheck::Err {
            code,
            line,
            part,
            message,
            ..
        } = DrawingCheck::from_source(read_repo_file(drawing, &policy))
        {
            findings.push(drawing_finding(
                drawing,
                line,
                code,
                drawing,
                format!("SVG layout {drawing}: {part}: {message}"),
            ));
        }
    }

    if let Some(st) = stats_out {
        st.drawings = validated_drawings.len();
    }
    findings
}

fn drawing_finding(
    path: &str,
    line: usize,
    code: &str,
    drawing: &str,
    detail: String,
) -> SvgLayoutFinding {
    let (order, severity, fix) = match code {
        "svg-unsafe-content" => (4, "error", format!("Remove or replace the refused SVG feature in {drawing}")),
        "svg-invalid-viewbox" => (5, "warn", format!(
            "Set a valid finite positive viewBox (e.g. viewBox=\"0 0 800 600\") on the root <svg> in {drawing}"
        )),
        _ => (4, "error", format!("Fix the XML syntax or drawing path in {drawing}")),
    };
    SvgLayoutFinding::new(path, line, order, code, "svg layout", severity, detail, fix)
}
