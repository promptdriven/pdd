// Prompt: prompts/cli/svg-layout.prompt.md

pub mod screen_compare;
pub mod screen_snapshot_js;
mod svg_appearance;
pub mod svg_xml;

use crate::ui::svg_xml::{classify_svg_error_code, safe_read, validate_svg_xml_all};
use pdd_core::discovery::markdown_refs::{
    appearance_path_candidates, appearance_references, mask_markdown_prose,
};
use pdd_core::prompt_meta::{
    extract_relative_markdown_links, scan_markdown_lines_and_fences,
    strip_prompt_metadata_preserving_lines, RelativeMarkdownLink,
};
use pdd_core::workspace::{load_workspace_policy, WorkspacePolicy};
use pdd_infra::path::{normalize_posix_path, posix_dirname};
use regex::Regex;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::sync::OnceLock;

const DESIGN_DOC_PATH: &str = "product/design.md";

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
struct DrawingError {
    missing_or_case: bool,
    code: &'static str,
    line: usize,
    part: String,
    message: String,
}

#[derive(Debug, Clone)]
enum DrawingCheck {
    Ok,
    Err(Vec<DrawingError>),
}

impl DrawingCheck {
    fn from_source(source: Result<String, String>) -> Self {
        match source {
            Ok(raw) => match validate_svg_xml_all(&raw) {
                Ok(_) => Self::Ok,
                Err(errs) => Self::Err(
                    errs.into_iter()
                        .map(|(part, message, line)| DrawingError {
                            missing_or_case: false,
                            code: classify_svg_error_code(part, &message),
                            line,
                            part: part.to_string(),
                            message,
                        })
                        .collect(),
                ),
            },
            Err(message) => Self::Err(vec![DrawingError {
                missing_or_case: ["No such file", "not found", "os error 2", "ENOENT"]
                    .iter()
                    .any(|needle| message.contains(needle)),
                code: "svg-invalid-xml",
                line: 1,
                part: "drawing".to_string(),
                message,
            }]),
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
    let has_design_doc = allowed_set.contains(DESIGN_DOC_PATH);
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
                            DrawingCheck::Err(vec![DrawingError {
                                missing_or_case: true,
                                code: "svg-invalid-xml",
                                line: 1,
                                part: "drawing".to_string(),
                                message: format!(
                                    "case mismatch: linked as \"{drawing}\" but Git-visible file is \"{ci}\" (fails on case-sensitive Linux CI)"
                                ),
                            }])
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

            if let DrawingCheck::Err(errors) = checked {
                let mut drawing_already_reported = false;
                for err in errors {
                    if req.skip_missing_drawing && err.missing_or_case {
                        continue;
                    }
                    let target_path = if in_repo && !err.missing_or_case {
                        drawing.as_str()
                    } else {
                        prompt.as_str()
                    };
                    if target_path == drawing && !drawing_already_reported {
                        if !reported_drawings.insert(drawing.clone()) {
                            break;
                        }
                        drawing_already_reported = true;
                    }
                    let target_line = if target_path == prompt.as_str() {
                        line_no
                    } else {
                        err.line
                    };
                    findings.push(drawing_finding(
                        target_path,
                        target_line,
                        err.code,
                        &drawing,
                        format!(
                            "SVG layout {prompt} -> {drawing}: {}: {}",
                            err.part, err.message
                        ),
                    ));
                }
            }
        }
        if has_design_doc && !excluded(prompt) {
            if let Some(finding) = missing_design_link_finding(prompt, &raw_prompt) {
                findings.push(finding);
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
        if let DrawingCheck::Err(errors) =
            DrawingCheck::from_source(read_repo_file(drawing, &policy))
        {
            for err in errors {
                findings.push(drawing_finding(
                    drawing,
                    err.line,
                    err.code,
                    drawing,
                    format!("SVG layout {drawing}: {}: {}", err.part, err.message),
                ));
            }
        }
    }

    // Fact-only duplicate visual check: flag distinct valid `.ui.svg` views whose
    // whitespace-normalized SVG content is byte-identical.
    let mut seen_svg_content: HashMap<String, String> = HashMap::new();
    for drawing in &validated_drawings {
        if excluded(drawing) || !allowed_set.contains(drawing) {
            continue;
        }
        if matches!(check_cache.get(drawing), Some(DrawingCheck::Err(_))) {
            continue;
        }
        let Ok(raw_svg) = read_repo_file(drawing, &policy) else {
            continue;
        };
        if validate_svg_xml_all(&raw_svg).is_err() {
            continue;
        }
        let normalized = normalize_svg_whitespace(&raw_svg);
        if normalized.is_empty() {
            continue;
        }
        if let Some(first_drawing) = seen_svg_content.get(&normalized) {
            findings.push(SvgLayoutFinding::new(
                drawing,
                1,
                5,
                "duplicate-visual-reference",
                "svg layout",
                "warn",
                format!(
                    "Two distinct views share identical SVG content ({drawing} matches {first_drawing}) — draw each screen/state's actual layout instead of copying a placeholder"
                ),
                format!(
                    "Draw the distinct layout for {drawing} instead of duplicating {first_drawing}"
                ),
            ));
        } else {
            seen_svg_content.insert(normalized, drawing.clone());
        }
    }

    if let Some(st) = stats_out {
        st.drawings = validated_drawings.len();
    }
    findings
}

fn normalize_svg_whitespace(raw: &str) -> String {
    raw.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .replace("> <", "><")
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

fn missing_design_link_finding(prompt: &str, raw_prompt: &str) -> Option<SvgLayoutFinding> {
    static H2_RE: OnceLock<Regex> = OnceLock::new();
    static DEPS_RE: OnceLock<Regex> = OnceLock::new();
    static HEADING_END_RE: OnceLock<Regex> = OnceLock::new();
    static DETAILS_BOUNDARY_RE: OnceLock<Regex> = OnceLock::new();

    let h2_re = H2_RE.get_or_init(|| Regex::new(r"^ {0,3}##[ \t]+(.+?)[ \t]*$").expect("re"));
    let deps_re = DEPS_RE.get_or_init(|| Regex::new(r"(?i)^dependencies\b").expect("re"));
    let heading_end_re =
        HEADING_END_RE.get_or_init(|| Regex::new(r"^ {0,3}#{1,2}[ \t]+").expect("re"));
    let details_re = DETAILS_BOUNDARY_RE
        .get_or_init(|| Regex::new(r"(?i)^ {0,3}</?details(?:\b|\s*>)").expect("re"));

    let cleaned = strip_prompt_metadata_preserving_lines(raw_prompt);
    let scan = scan_markdown_lines_and_fences(&cleaned);

    let mut in_appearance = false;
    let mut in_deps = false;
    let mut appearance_line_nums = HashSet::new();
    let mut first_svg_line: Option<usize> = None;
    let mut deps_lines: Vec<String> = Vec::new();

    for item in scan.prose_lines() {
        let trimmed = item.text().trim_end();
        if details_re.is_match(trimmed) {
            in_appearance = false;
            in_deps = false;
            continue;
        }
        if let Some(cap) = h2_re.captures(trimmed) {
            let title = cap[1].trim();
            in_appearance = title.eq_ignore_ascii_case("appearance");
            in_deps = deps_re.is_match(title);
            continue;
        }
        if heading_end_re.is_match(trimmed) {
            in_appearance = false;
            in_deps = false;
            continue;
        }
        if in_appearance {
            appearance_line_nums.insert(item.line_no());
            if first_svg_line.is_none()
                && appearance_references(item.text())
                    .keys()
                    .any(|path| path.to_ascii_lowercase().ends_with(".ui.svg"))
            {
                first_svg_line = Some(item.line_no());
            }
        } else if in_deps {
            deps_lines.push(item.text().to_string());
        }
    }

    if appearance_line_nums.is_empty() {
        return None;
    }

    let links = extract_relative_markdown_links(raw_prompt, prompt);
    let ref_svg_line = links
        .iter()
        .filter(|link| {
            appearance_line_nums.contains(&link.line())
                && link.target().to_ascii_lowercase().ends_with(".ui.svg")
        })
        .map(RelativeMarkdownLink::line)
        .min();
    let line = match (first_svg_line, ref_svg_line) {
        (Some(a), Some(b)) => a.min(b),
        (Some(a), None) => a,
        (None, Some(b)) => b,
        (None, None) => return None,
    };

    if links_design_doc(&links, &deps_lines) {
        return None;
    }

    let rel_link = relative_design_link(prompt);
    Some(SvgLayoutFinding::new(
        prompt,
        line,
        5,
        "ui-missing-design-link",
        "svg layout",
        "warn",
        format!(
            "UI screen prompt {prompt} references a .ui.svg drawing without linking {DESIGN_DOC_PATH} under ## Dependencies"
        ),
        format!(
            "Add `[Design]({rel_link})` under `## Dependencies` in {prompt} so {DESIGN_DOC_PATH} stays in the runtime upload closure"
        ),
    ))
}

fn links_design_doc(links: &[RelativeMarkdownLink], deps_lines: &[String]) -> bool {
    if links.iter().any(|link| {
        link.in_dependencies()
            && !link.is_image()
            && (link.target() == DESIGN_DOC_PATH
                || normalize_posix_path(link.raw_target()) == DESIGN_DOC_PATH)
    }) {
        return true;
    }
    static ROOTED_LINK_RE: OnceLock<Regex> = OnceLock::new();
    let rooted_re = ROOTED_LINK_RE.get_or_init(|| {
        Regex::new(r#"(?:^|[^!])\[[^\[\]\r\n]*\]\(\s*<?(/[^()\s<>#\r\n?]+)"#).expect("re")
    });
    deps_lines.iter().any(|line| {
        let masked = mask_markdown_prose(line);
        rooted_re
            .captures_iter(&masked)
            .any(|cap| normalize_posix_path(cap[1].trim_start_matches('/')) == DESIGN_DOC_PATH)
    })
}

fn relative_design_link(prompt: &str) -> String {
    let dir = posix_dirname(prompt);
    if dir.is_empty() || dir == "." {
        return DESIGN_DOC_PATH.to_string();
    }
    let from: Vec<&str> = dir.split('/').filter(|s| !s.is_empty()).collect();
    let to: Vec<&str> = DESIGN_DOC_PATH.split('/').collect();
    let common = from.iter().zip(&to).take_while(|(a, b)| a == b).count();
    let mut parts = vec![".."; from.len() - common];
    parts.extend_from_slice(&to[common..]);
    parts.join("/")
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use tempfile::TempDir;

    fn make_repo(files: &[(&str, &str)]) -> (TempDir, Vec<String>) {
        let tmp = tempfile::tempdir().unwrap();
        let mut names = Vec::new();
        for (rel, body) in files {
            let abs = tmp.path().join(rel);
            fs::create_dir_all(abs.parent().unwrap()).unwrap();
            fs::write(abs, body).unwrap();
            names.push((*rel).to_string());
        }
        (tmp, names)
    }

    const VALID_SVG: &str =
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 390 844\" width=\"390\" height=\"844\"/>\n";

    #[test]
    fn relative_design_link_computes_exact_paths() {
        assert_eq!(relative_design_link("home.prompt.md"), "product/design.md");
        assert_eq!(
            relative_design_link("prompts/home.prompt.md"),
            "../product/design.md"
        );
        assert_eq!(
            relative_design_link("prompts/phone/inbox.prompt.md"),
            "../../product/design.md"
        );
        assert_eq!(relative_design_link("product/home.prompt.md"), "design.md");
    }

    #[test]
    fn warns_only_when_design_doc_exists_and_ui_prompt_omits_dep_link() {
        let prompt_missing =
            "# Home\n\n## Appearance\n\n![Home](views/home.ui.svg)\n\n## Dependencies\n\nNone.\n";
        let (tmp, files) = make_repo(&[
            ("product/design.md", "# Design\n"),
            ("prompts/views/home.ui.svg", VALID_SVG),
            ("prompts/home.prompt.md", prompt_missing),
        ]);
        let findings = collect_svg_layout_findings(
            &SvgLayoutRequest {
                root: tmp.path(),
                files: &files,
                prompt_paths: None,
                skip_missing_drawing: false,
            },
            None,
            None,
        );
        assert_eq!(findings.len(), 1, "{findings:?}");
        let (path, line, order, code, category, sev, detail, fix) =
            findings[0].clone().into_parts();
        assert_eq!(
            (
                path.as_str(),
                line,
                order,
                code.as_str(),
                category.as_str(),
                sev.as_str()
            ),
            (
                "prompts/home.prompt.md",
                5,
                5,
                "ui-missing-design-link",
                "svg layout",
                "warn"
            )
        );
        assert!(detail.contains("product/design.md"), "{detail}");
        assert!(fix.contains("[Design](../product/design.md)"), "{fix}");
    }

    #[test]
    fn accepts_relative_anchored_and_rooted_design_links_and_skips_body_only_or_fenced() {
        for dep in [
            "- [Design](../product/design.md)",
            "- [Design](../product/design.md#palette)",
            "- [Design](product/design.md)",
            "- [Design](/product/design.md#colors)",
        ] {
            let prompt = format!(
                "# Home\n\n## Appearance\n\n![Home](views/home.ui.svg)\n\n## Dependencies\n\n{dep}\n"
            );
            assert!(
                missing_design_link_finding("prompts/home.prompt.md", &prompt).is_none(),
                "expected no warning for {dep}"
            );
        }

        // Link only in body (outside ## Dependencies) still warns.
        let body_only = "# Home\n\n## Appearance\n\n![Home](views/home.ui.svg)\n\n## Notes\n\nSee [Design](../product/design.md).\n";
        assert!(missing_design_link_finding("prompts/home.prompt.md", body_only).is_some());

        // .ui.svg only mentioned outside ## Appearance or in a fenced block does not warn.
        let prose_only = "# Docs\n\nSee ![Home](views/home.ui.svg).\n";
        assert!(missing_design_link_finding("prompts/docs.prompt.md", prose_only).is_none());

        let fenced_only = "# Home\n\n## Appearance\n\n```md\n![Home](views/home.ui.svg)\n```\n";
        assert!(missing_design_link_finding("prompts/home.prompt.md", fenced_only).is_none());

        // Reference-style .ui.svg inside ## Appearance is detected.
        let ref_style = "# Home\n\n## Appearance\n\n![Home][h]\n\n[h]: views/home.ui.svg\n";
        let f = missing_design_link_finding("prompts/home.prompt.md", ref_style).unwrap();
        assert_eq!(f.into_parts().1, 5);
    }

    #[test]
    fn skips_fixture_dirs_and_missing_design_doc() {
        let prompt = "# Home\n\n## Appearance\n\n![Home](views/home.ui.svg)\n";
        let (tmp, files) = make_repo(&[
            ("product/design.md", "# Design\n"),
            ("test/fixtures/ui/views/home.ui.svg", VALID_SVG),
            ("test/fixtures/ui/home.prompt.md", prompt),
        ]);
        let findings = collect_svg_layout_findings(
            &SvgLayoutRequest {
                root: tmp.path(),
                files: &files,
                prompt_paths: None,
                skip_missing_drawing: false,
            },
            None,
            None,
        );
        assert!(findings.is_empty(), "{findings:?}");

        let (tmp2, files2) = make_repo(&[
            ("prompts/views/home.ui.svg", VALID_SVG),
            ("prompts/home.prompt.md", prompt),
        ]);
        let findings2 = collect_svg_layout_findings(
            &SvgLayoutRequest {
                root: tmp2.path(),
                files: &files2,
                prompt_paths: None,
                skip_missing_drawing: false,
            },
            None,
            None,
        );
        assert!(findings2.is_empty(), "{findings2:?}");
    }

    #[test]
    fn duplicate_visual_reference_flags_identical_distinct_views_and_allows_shared_or_distinct() {
        let svg_a = "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 400 300\">\n  <rect x=\"10\" y=\"10\" width=\"380\" height=\"60\"/>\n  <text x=\"24\" y=\"48\">Home</text>\n</svg>\n";
        let svg_a_reformatted = "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 400 300\"><rect x=\"10\" y=\"10\" width=\"380\" height=\"60\"/><text x=\"24\" y=\"48\">Home</text></svg>";
        let svg_b = "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 400 300\">\n  <rect x=\"10\" y=\"10\" width=\"380\" height=\"60\"/>\n  <text x=\"24\" y=\"48\">Settings</text>\n</svg>\n";

        // 1. Two distinct views with whitespace-normalized identical SVG content -> warning.
        let (tmp, files) = make_repo(&[
            ("prompts/views/home.ui.svg", svg_a),
            ("prompts/views/settings.ui.svg", svg_a_reformatted),
            (
                "prompts/home.prompt.md",
                "# Home\n\n## Appearance\n\n![Home](views/home.ui.svg)\n",
            ),
            (
                "prompts/settings.prompt.md",
                "# Settings\n\n## Appearance\n\n![Settings](views/settings.ui.svg)\n",
            ),
        ]);
        let findings = collect_svg_layout_findings(
            &SvgLayoutRequest {
                root: tmp.path(),
                files: &files,
                prompt_paths: None,
                skip_missing_drawing: false,
            },
            None,
            None,
        );
        let dups: Vec<_> = findings
            .iter()
            .filter(|f| f.code() == "duplicate-visual-reference")
            .collect();
        assert_eq!(dups.len(), 1, "{findings:?}");
        assert!(dups[0].detail().contains("prompts/views/settings.ui.svg"));
        assert!(dups[0].detail().contains("prompts/views/home.ui.svg"));

        // 2. Two screens legitimately referencing the exact SAME .ui.svg path -> 0 findings.
        let (tmp_shared, files_shared) = make_repo(&[
            ("prompts/views/shared.ui.svg", svg_a),
            (
                "prompts/a.prompt.md",
                "# A\n\n## Appearance\n\n![A](views/shared.ui.svg)\n",
            ),
            (
                "prompts/b.prompt.md",
                "# B\n\n## Appearance\n\n![B](views/shared.ui.svg)\n",
            ),
        ]);
        let shared_findings = collect_svg_layout_findings(
            &SvgLayoutRequest {
                root: tmp_shared.path(),
                files: &files_shared,
                prompt_paths: None,
                skip_missing_drawing: false,
            },
            None,
            None,
        );
        assert!(shared_findings.is_empty(), "{shared_findings:?}");

        // 3. Two distinct views with genuinely distinct content -> 0 findings.
        let (tmp_diff, files_diff) = make_repo(&[
            ("prompts/views/home.ui.svg", svg_a),
            ("prompts/views/settings.ui.svg", svg_b),
            (
                "prompts/home.prompt.md",
                "# Home\n\n## Appearance\n\n![Home](views/home.ui.svg)\n",
            ),
            (
                "prompts/settings.prompt.md",
                "# Settings\n\n## Appearance\n\n![Settings](views/settings.ui.svg)\n",
            ),
        ]);
        let diff_findings = collect_svg_layout_findings(
            &SvgLayoutRequest {
                root: tmp_diff.path(),
                files: &files_diff,
                prompt_paths: None,
                skip_missing_drawing: false,
            },
            None,
            None,
        );
        assert!(diff_findings.is_empty(), "{diff_findings:?}");
    }
}
