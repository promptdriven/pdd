// Prompt: prompts/cli/svg-layout.prompt.md

pub mod screen_compare;
pub mod screen_snapshot_js;
mod svg_appearance;
pub mod svg_xml;

use crate::ui::svg_xml::{classify_svg_error_code, safe_read, validate_svg_xml_with_location};
use pdd_core::discovery::markdown_refs::{
    appearance_path_candidates, appearance_references, appearance_target, mask_markdown_prose,
};
use pdd_core::prompt_meta::{
    extract_relative_markdown_links, strip_prompt_metadata_preserving_lines, RelativeMarkdownLink,
};
use pdd_core::workspace::{load_workspace_policy, WorkspacePolicy};
use pdd_infra::path::{
    decode_uri_component_lossy, ends_with_ascii_ci, normalize_posix_path, posix_dirname,
};
use pdd_infra::redact::format_teaching_detail;
use regex::Regex;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::sync::OnceLock;

const DESIGN_DOC_PATH: &str = "product/design.md";
const UI_MISSING_DESIGN_LINK: &str = "ui-missing-design-link";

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
    let has_design_doc = allowed_set.contains(DESIGN_DOC_PATH);
    for prompt in &target_prompts {
        let Ok(raw_prompt) = read_repo_file(prompt, &policy) else {
            continue;
        };
        let names_svg = raw_prompt.to_ascii_lowercase().contains(".ui.svg");
        if !names_svg && !raw_prompt.contains('%') {
            continue;
        }
        if has_design_doc && !excluded(prompt) {
            let masked = mask_markdown_prose(&strip_prompt_metadata_preserving_lines(&raw_prompt));
            let (appearance_lines, appearance_only) = appearance_section_lines(&masked);
            if !appearance_lines.is_empty() {
                let links = extract_relative_markdown_links(&masked, prompt);
                if let Some(first_svg_line) =
                    first_appearance_ui_svg_line(&appearance_lines, &appearance_only, &links)
                {
                    if !links_design_doc_in_dependencies(&links) {
                        findings.push(missing_design_link_finding(prompt, first_svg_line));
                    }
                }
            }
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

fn relative_posix_link(from_file: &str, to_file: &str) -> String {
    let from_dir = posix_dirname(from_file);
    let from_parts: Vec<&str> = if from_dir == "." || from_dir.is_empty() {
        Vec::new()
    } else {
        from_dir.split('/').filter(|s| !s.is_empty()).collect()
    };
    let to_parts: Vec<&str> = to_file.split('/').filter(|s| !s.is_empty()).collect();
    let common = from_parts
        .iter()
        .zip(to_parts.iter())
        .take_while(|(a, b)| a == b)
        .count();
    let mut rel = Vec::with_capacity((from_parts.len() - common) + (to_parts.len() - common));
    rel.extend(std::iter::repeat_n("..", from_parts.len() - common));
    rel.extend_from_slice(&to_parts[common..]);
    rel.join("/")
}

fn appearance_section_lines(masked: &str) -> (HashSet<usize>, String) {
    static HEADING_RE: OnceLock<Regex> = OnceLock::new();
    static DETAILS_CLOSE_RE: OnceLock<Regex> = OnceLock::new();
    let heading_re = HEADING_RE
        .get_or_init(|| Regex::new(r"^ {0,3}(#{1,2})[ \t]+(.+?)(?:[ \t]+#+)?[ \t]*$").expect("re"));
    let details_close_re =
        DETAILS_CLOSE_RE.get_or_init(|| Regex::new(r"(?i)^ {0,3}</details\s*>$").expect("re"));

    let mut line_set = HashSet::new();
    let mut appearance_only = String::with_capacity(masked.len());
    let mut in_appearance = false;

    for (idx, raw_line) in masked.split('\n').enumerate() {
        if idx > 0 {
            appearance_only.push('\n');
        }
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let line_no = idx + 1;
        if details_close_re.is_match(line.trim_end()) {
            in_appearance = false;
            continue;
        }
        if let Some(cap) = heading_re.captures(line) {
            in_appearance = &cap[1] == "##" && cap[2].trim().eq_ignore_ascii_case("appearance");
            continue;
        }
        if in_appearance {
            line_set.insert(line_no);
            appearance_only.push_str(line);
        }
    }

    (line_set, appearance_only)
}

fn first_appearance_ui_svg_line(
    appearance_lines: &HashSet<usize>,
    appearance_only: &str,
    links: &[RelativeMarkdownLink],
) -> Option<usize> {
    let mut first_line: Option<usize> = None;
    let mut record = |line: usize| {
        first_line = Some(first_line.map_or(line, |cur| cur.min(line)));
    };

    for link in links {
        if !appearance_lines.contains(&link.line()) {
            continue;
        }
        if appearance_target(link.raw_target())
            .is_some_and(|path| ends_with_ascii_ci(&path, ".ui.svg"))
        {
            record(link.line());
        }
    }

    if appearance_only.contains('<') {
        static IMG_RE: OnceLock<Regex> = OnceLock::new();
        static ATTR_RE: OnceLock<Regex> = OnceLock::new();
        let img = IMG_RE
            .get_or_init(|| Regex::new(r#"(?i)<img\s+(?:[^>"']|"[^"]*"|'[^']*')*>"#).expect("re"));
        let attr = ATTR_RE.get_or_init(|| {
            Regex::new(r#"(?i)\s+([^\s=<>"']+)\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'=<>`]+))"#)
                .expect("re")
        });
        for tag in img.find_iter(appearance_only) {
            for cap in attr.captures_iter(tag.as_str()) {
                if cap[1].eq_ignore_ascii_case("src") {
                    if let Some(src) = cap.get(2).or_else(|| cap.get(3)).or_else(|| cap.get(4)) {
                        if appearance_target(src.as_str())
                            .is_some_and(|path| ends_with_ascii_ci(&path, ".ui.svg"))
                        {
                            let line = 1 + appearance_only[..tag.start()]
                                .bytes()
                                .filter(|&b| b == b'\n')
                                .count();
                            record(line);
                        }
                    }
                    break;
                }
            }
        }
    }

    first_line
}

fn links_design_doc_in_dependencies(links: &[RelativeMarkdownLink]) -> bool {
    links.iter().any(|link| {
        if !link.in_dependencies() {
            return false;
        }
        if link.target().trim_end_matches('/') == DESIGN_DOC_PATH {
            return true;
        }
        let decoded = decode_uri_component_lossy(link.raw_target());
        let rooted = normalize_posix_path(decoded.trim_end_matches('/'));
        rooted == DESIGN_DOC_PATH
    })
}

fn missing_design_link_finding(prompt: &str, line: usize) -> SvgLayoutFinding {
    let rel_link = relative_posix_link(prompt, DESIGN_DOC_PATH);
    let fix = format!("Add `- [Design]({rel_link})` under `## Dependencies` in {prompt}");
    let detail = format_teaching_detail(
        &format!(
            "{prompt} references a .ui.svg drawing under ## Appearance while {DESIGN_DOC_PATH} exists, but does not link {DESIGN_DOC_PATH} under ## Dependencies"
        ),
        &fix,
        "pdd lint",
    );
    SvgLayoutFinding::new(
        prompt,
        line,
        5,
        UI_MISSING_DESIGN_LINK,
        "svg layout",
        "warn",
        detail,
        fix,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use tempfile::tempdir;

    const VALID_SVG: &str = "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 390 844\" width=\"390\" height=\"844\"><rect id=\"card\" x=\"16\" y=\"16\" width=\"358\" height=\"120\"/></svg>\n";

    fn write_file(root: &Path, rel: &str, content: &str) {
        let full = root.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(full, content).unwrap();
    }

    fn run_collect(
        root: &Path,
        files: &[&str],
        prompt_paths: &[&str],
    ) -> (Vec<SvgLayoutFinding>, SvgLayoutStats) {
        let files_vec: Vec<String> = files.iter().map(|s| (*s).to_string()).collect();
        let prompts_vec: Vec<String> = prompt_paths.iter().map(|s| (*s).to_string()).collect();
        let mut stats = SvgLayoutStats::default();
        let findings = collect_svg_layout_findings(
            &SvgLayoutRequest {
                root,
                files: &files_vec,
                prompt_paths: Some(&prompts_vec),
                skip_missing_drawing: true,
            },
            None,
            Some(&mut stats),
        );
        (findings, stats)
    }

    #[test]
    fn ui_missing_design_link_warns_at_first_appearance_svg_line_with_relative_fix() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        write_file(root, "product/design.md", "# Design tokens\n");
        write_file(root, "prompts/views/inbox.ui.svg", VALID_SVG);
        write_file(root, "prompts/views/empty.ui.svg", VALID_SVG);
        write_file(
            root,
            "prompts/inbox.prompt.md",
            concat!(
                "# Inbox\n",
                "\n",
                "## Appearance\n",
                "\n",
                "Fidelity: Relational\n",
                "\n",
                "![Inbox](views/inbox.ui.svg)\n",
                "![Empty](views/empty.ui.svg)\n",
                "\n",
                "<details>\n",
                "<summary>Inputs, outputs &amp; dependencies</summary>\n",
                "\n",
                "## Controls\n",
                "\n",
                "| Control | Tag#id | Takes | Returns | Calls |\n",
                "|---|---|---|---|---|\n",
                "| Refresh | `button#refresh` | `click` | `state.items` | — |\n",
                "\n",
                "</details>\n",
            ),
        );

        let (findings, stats) = run_collect(
            root,
            &[
                "product/design.md",
                "prompts/inbox.prompt.md",
                "prompts/views/inbox.ui.svg",
                "prompts/views/empty.ui.svg",
            ],
            &["prompts/inbox.prompt.md"],
        );
        assert_eq!(stats.drawings, 2);
        assert_eq!(findings.len(), 1, "{findings:?}");
        let (path, line, _order, code, category, sev, detail, fix) =
            findings[0].clone().into_parts();
        assert_eq!(path, "prompts/inbox.prompt.md");
        assert_eq!(line, 7);
        assert_eq!(code, UI_MISSING_DESIGN_LINK);
        assert_eq!(category, "svg layout");
        assert_eq!(sev, "warn");
        assert!(
            detail.contains("[Design](../product/design.md)"),
            "{detail}"
        );
        assert!(fix.contains("[Design](../product/design.md)"), "{fix}");
    }

    #[test]
    fn ui_missing_design_link_suggests_exact_relative_paths_for_nested_and_root_prompts() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        write_file(root, "product/design.md", "# Design tokens\n");
        write_file(root, "prompts/phone/views/inbox.ui.svg", VALID_SVG);
        write_file(root, "views/root.ui.svg", VALID_SVG);
        write_file(
            root,
            "prompts/phone/inbox.prompt.md",
            "# Phone Inbox\n\n## Appearance\n\nFidelity: Relational\n\n![Inbox](views/inbox.ui.svg)\n",
        );
        write_file(
            root,
            "screen.prompt.md",
            "# Root Screen\n\n## Appearance\n\n![Root](views/root.ui.svg)\n",
        );

        let (findings, _) = run_collect(
            root,
            &[
                "product/design.md",
                "prompts/phone/inbox.prompt.md",
                "prompts/phone/views/inbox.ui.svg",
                "screen.prompt.md",
                "views/root.ui.svg",
            ],
            &["prompts/phone/inbox.prompt.md", "screen.prompt.md"],
        );
        assert_eq!(findings.len(), 2, "{findings:?}");
        let nested = findings
            .iter()
            .find(|f| f.file_path == "prompts/phone/inbox.prompt.md")
            .unwrap();
        assert_eq!(nested.line, 7);
        assert!(nested.fix.contains("[Design](../../product/design.md)"));

        let top = findings
            .iter()
            .find(|f| f.file_path == "screen.prompt.md")
            .unwrap();
        assert_eq!(top.line, 5);
        assert!(top.fix.contains("[Design](product/design.md)"));
    }

    #[test]
    fn ui_missing_design_link_accepts_relative_anchored_rooted_and_ref_links() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        write_file(root, "product/design.md", "# Design tokens\n\n## Palette\n");
        write_file(root, "prompts/views/inbox.ui.svg", VALID_SVG);
        write_file(root, "prompts/phone/views/inbox.ui.svg", VALID_SVG);

        write_file(
            root,
            "prompts/rel.prompt.md",
            "# Rel\n\n## Appearance\n\n![Inbox](views/inbox.ui.svg)\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Dependencies\n\n- [Design](../product/design.md)\n\n</details>\n",
        );
        write_file(
            root,
            "prompts/phone/anchor.prompt.md",
            "# Anchor\n\n## Appearance\n\n![Inbox](views/inbox.ui.svg)\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Dependencies\n\n- [Design tokens](../../product/design.md#palette)\n\n</details>\n",
        );
        write_file(
            root,
            "prompts/rooted.prompt.md",
            "# Rooted\n\n## Appearance\n\n![Inbox](views/inbox.ui.svg)\n\n## Dependencies\n\n- [Design](product/design.md#palette)\n",
        );
        write_file(
            root,
            "prompts/reflink.prompt.md",
            "# RefLink\n\n## Appearance\n\n![Inbox](views/inbox.ui.svg)\n\n## Dependencies\n\n- [Design][design-doc]\n\n[design-doc]: ../product/design.md\n",
        );

        let (findings, _) = run_collect(
            root,
            &[
                "product/design.md",
                "prompts/rel.prompt.md",
                "prompts/phone/anchor.prompt.md",
                "prompts/rooted.prompt.md",
                "prompts/reflink.prompt.md",
                "prompts/views/inbox.ui.svg",
                "prompts/phone/views/inbox.ui.svg",
            ],
            &[
                "prompts/rel.prompt.md",
                "prompts/phone/anchor.prompt.md",
                "prompts/rooted.prompt.md",
                "prompts/reflink.prompt.md",
            ],
        );
        assert!(findings.is_empty(), "expected 0 findings, got {findings:?}");
    }

    #[test]
    fn ui_missing_design_link_rejects_prose_fence_comment_and_appearance_placement() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        write_file(root, "product/design.md", "# Design tokens\n");
        write_file(root, "prompts/views/inbox.ui.svg", VALID_SVG);

        write_file(
            root,
            "prompts/prose.prompt.md",
            "# Prose\n\n## Appearance\n\n![Inbox](views/inbox.ui.svg)\n\n## Dependencies\n\nFollow product/design.md for colors.\n",
        );
        write_file(
            root,
            "prompts/fenced.prompt.md",
            "# Fenced\n\n## Appearance\n\n![Inbox](views/inbox.ui.svg)\n\n## Dependencies\n\n```markdown\n- [Design](../product/design.md)\n```\n",
        );
        write_file(
            root,
            "prompts/commented.prompt.md",
            "# Commented\n\n## Appearance\n\n![Inbox](views/inbox.ui.svg)\n\n## Dependencies\n\n<!-- [Design](../product/design.md) -->\n",
        );
        write_file(
            root,
            "prompts/under-appearance.prompt.md",
            "# UnderAppearance\n\n## Appearance\n\n![Inbox](views/inbox.ui.svg)\nSee [Design](../product/design.md).\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Dependencies\n\n</details>\n",
        );
        write_file(
            root,
            "prompts/after-details.prompt.md",
            "# AfterDetails\n\n## Appearance\n\n![Inbox](views/inbox.ui.svg)\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Dependencies\n\n</details>\n\nSee [Design](../product/design.md) in the body.\n",
        );

        let prompts = [
            "prompts/prose.prompt.md",
            "prompts/fenced.prompt.md",
            "prompts/commented.prompt.md",
            "prompts/under-appearance.prompt.md",
            "prompts/after-details.prompt.md",
        ];
        let mut files = vec!["product/design.md", "prompts/views/inbox.ui.svg"];
        files.extend(prompts);

        let (findings, _) = run_collect(root, &files, &prompts);
        assert_eq!(findings.len(), prompts.len(), "{findings:?}");
        for prompt in prompts {
            let hit = findings
                .iter()
                .find(|f| f.file_path == prompt)
                .unwrap_or_else(|| panic!("expected finding for {prompt}: {findings:?}"));
            assert_eq!(hit.code, UI_MISSING_DESIGN_LINK);
            assert_eq!(hit.default_severity, "warn");
            assert_eq!(hit.line, 5);
        }
    }

    #[test]
    fn ui_missing_design_link_handles_img_tag_and_ignores_fenced_svg_under_appearance() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        write_file(root, "product/design.md", "# Design tokens\n");
        write_file(root, "prompts/views/inbox.ui.svg", VALID_SVG);
        write_file(
            root,
            "prompts/img-tag.prompt.md",
            "# ImgTag\n\n## Appearance\n\n<img src=\"views/inbox.ui.svg\" width=\"390\" alt=\"Inbox\">\n",
        );
        write_file(
            root,
            "prompts/fenced-svg.prompt.md",
            "# FencedSvg\n\n## Appearance\n\n```markdown\n![Inbox](views/inbox.ui.svg)\n```\n\n<!-- ![Inbox](views/inbox.ui.svg) -->\n",
        );

        let (findings, _) = run_collect(
            root,
            &[
                "product/design.md",
                "prompts/img-tag.prompt.md",
                "prompts/fenced-svg.prompt.md",
                "prompts/views/inbox.ui.svg",
            ],
            &["prompts/img-tag.prompt.md", "prompts/fenced-svg.prompt.md"],
        );
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert_eq!(findings[0].file_path, "prompts/img-tag.prompt.md");
        assert_eq!(findings[0].code, UI_MISSING_DESIGN_LINK);
        assert_eq!(findings[0].line, 5);
    }

    #[test]
    fn ui_missing_design_link_has_zero_false_positives() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        write_file(root, "product/design.md", "# Design tokens\n");
        write_file(root, "prompts/views/inbox.ui.svg", VALID_SVG);
        write_file(root, "fixtures/demo/prompts/views/inbox.ui.svg", VALID_SVG);
        write_file(root, ".pdd/prompts/views/inbox.ui.svg", VALID_SVG);
        write_file(
            root,
            "prompts/non-ui.prompt.md",
            "# Orders API\n\nMentions ![Example](views/inbox.ui.svg) only outside Appearance.\n",
        );
        write_file(
            root,
            "fixtures/demo/prompts/inbox.prompt.md",
            "# Fixture\n\n## Appearance\n\n![Inbox](views/inbox.ui.svg)\n",
        );
        write_file(
            root,
            ".pdd/prompts/inbox.prompt.md",
            "# Internal\n\n## Appearance\n\n![Inbox](views/inbox.ui.svg)\n",
        );
        write_file(
            root,
            "prompts/screen.prompt.md",
            "# Screen\n\n## Appearance\n\n![Inbox](views/inbox.ui.svg)\n",
        );

        let (findings, _) = run_collect(
            root,
            &[
                "product/design.md",
                "prompts/non-ui.prompt.md",
                "fixtures/demo/prompts/inbox.prompt.md",
                ".pdd/prompts/inbox.prompt.md",
                "prompts/views/inbox.ui.svg",
                "fixtures/demo/prompts/views/inbox.ui.svg",
                ".pdd/prompts/views/inbox.ui.svg",
            ],
            &[
                "prompts/non-ui.prompt.md",
                "fixtures/demo/prompts/inbox.prompt.md",
                ".pdd/prompts/inbox.prompt.md",
            ],
        );
        assert!(findings.is_empty(), "{findings:?}");

        // Without product/design.md in workspace files, UI screen never warns.
        let (no_design_findings, stats) = run_collect(
            root,
            &["prompts/screen.prompt.md", "prompts/views/inbox.ui.svg"],
            &["prompts/screen.prompt.md"],
        );
        assert_eq!(stats.drawings, 1);
        assert!(no_design_findings.is_empty(), "{no_design_findings:?}");
    }
}
