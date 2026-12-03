pub mod screen_compare;
pub mod screen_design;
pub mod screen_snapshot_js;
pub mod svg_xml;

use crate::ui::svg_xml::{classify_svg_error_code, safe_read, validate_svg_xml};
use pdd_core::prompt_meta::{
    scan_markdown_lines_and_fences, strip_inline_code_spans_preserving_lines,
    strip_prompt_metadata_preserving_lines,
};
use pdd_core::workspace::{load_workspace_policy, WorkspacePolicy};
use pdd_infra::path::{join_posix, normalize_posix_path, posix_dirname};
use regex::Regex;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::sync::OnceLock;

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

fn normalize_key(text: &str) -> String {
    text.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_ascii_lowercase()
}

fn find_malformed_markdown_comment(raw_text: &str) -> Option<&'static str> {
    static OPEN_RE: OnceLock<Regex> = OnceLock::new();
    static CLOSE_RE: OnceLock<Regex> = OnceLock::new();
    let open_re = OPEN_RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})(.*)$").expect("re"));
    let close_re = CLOSE_RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})\s*$").expect("re"));

    let cleaned = strip_prompt_metadata_preserving_lines(raw_text);
    let mut fence: Option<(char, usize)> = None;
    let mut outside: Vec<&str> = Vec::new();
    for raw_line in cleaned.split('\n') {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if let Some((fch, flen)) = fence {
            if let Some(cap) = close_re.captures(line) {
                let m = &cap[1];
                if m.starts_with(fch) && m.len() >= flen {
                    fence = None;
                }
            }
            outside.push("");
            continue;
        }
        if let Some(cap) = open_re.captures(line) {
            let m = &cap[1];
            let rest = &cap[2];
            let fch = m.chars().next().unwrap_or('`');
            if !(fch == '`' && rest.contains('`')) {
                fence = Some((fch, m.len()));
                outside.push("");
                continue;
            }
        }
        outside.push(line);
    }
    static BLANK_LINE: OnceLock<Regex> = OnceLock::new();
    let blank_line = BLANK_LINE.get_or_init(|| Regex::new(r"\n[ \t]*\n").expect("re"));
    let text = outside.join("\n");
    let mut pos = 0usize;
    while pos < text.len() {
        let Some(rel_start) = text[pos..].find("<!--") else {
            break;
        };
        let start = pos + rel_start;
        if let Some(tick) = text[pos..start].find('`') {
            let span = &text[pos + tick..];
            let content = span.trim_start_matches('`');
            let opening_len = span.len() - content.len();
            let paragraph = &content[..blank_line
                .find(content)
                .map_or(content.len(), |m| m.start())];
            let mut rest = paragraph;
            pos += tick + opening_len;
            while let Some(close) = rest.find('`') {
                let run = &rest[close..];
                rest = run.trim_start_matches('`');
                if run.len() - rest.len() == opening_len {
                    pos += paragraph.len() - rest.len();
                    break;
                }
            }
            continue;
        }
        let Some(rel_end) = text[start + 4..].find("-->") else {
            return Some("unterminated HTML comment");
        };
        let end = start + 4 + rel_end;
        let body = &text[start + 4..end];
        if body.contains("<!--") || body.contains("--") || body.ends_with('-') {
            return Some("malformed HTML comment");
        }
        pos = end + 3;
    }
    None
}

fn is_local_svg(value: &str) -> bool {
    static NON_LOCAL_RE: OnceLock<Regex> = OnceLock::new();
    static EXT_RE: OnceLock<Regex> = OnceLock::new();
    if value.is_empty() {
        return false;
    }
    let non_local =
        NON_LOCAL_RE.get_or_init(|| Regex::new(r"(?i)^(?:[a-z][a-z\d+.-]*:|//|#)").expect("re"));
    let ext = EXT_RE.get_or_init(|| Regex::new(r"(?i)\.ui\.svg(?:#.*)?$").expect("re"));
    !non_local.is_match(value) && ext.is_match(value)
}

fn extract_svg_link_info(raw_prompt: &str) -> (BTreeMap<String, usize>, HashSet<String>) {
    static REF_DEF_RE: OnceLock<Regex> = OnceLock::new();
    static INLINE_RE: OnceLock<Regex> = OnceLock::new();
    static REF_USE_RE: OnceLock<Regex> = OnceLock::new();
    static SHORT_REF_RE: OnceLock<Regex> = OnceLock::new();
    static H2_RE: OnceLock<Regex> = OnceLock::new();
    static DEPS_RE: OnceLock<Regex> = OnceLock::new();

    let ref_def_re = REF_DEF_RE.get_or_init(|| {
        Regex::new(
            r#"^[ \t]*\[([^\]\r\n]+)\]:[ \t]*(?:<([^>#\r\n]+)(?:#[^>\r\n]*)?>|([^\s>#\r\n]+)(?:#[^\s>\r\n]*)?)(?:[ \t]+(?:"[^"\n]*"|'[^'\n]*'|\([^)\n]*\)))?[ \t]*$"#,
        )
        .expect("re")
    });
    let inline_re = INLINE_RE.get_or_init(|| {
        Regex::new(
            r#"(!?)\[[^\[\]\r\n]*\]\(\s*(?:<([^>#\r\n]+)(?:#[^>\r\n]*)?>|([^\s)#\r\n]+)(?:#[^\s)\r\n]*)?)(?:\s+["'][^)\r\n]*)?\)"#,
        )
        .expect("re")
    });
    let ref_use_re = REF_USE_RE
        .get_or_init(|| Regex::new(r"(!?)\[([^\[\]\r\n]*)\]\[([^\[\]\r\n]*)\]").expect("re"));
    let short_ref_re =
        SHORT_REF_RE.get_or_init(|| Regex::new(r"(!?)\[([^\[\]\r\n]+)\]").expect("re"));
    let h2_re = H2_RE.get_or_init(|| Regex::new(r"^ {0,3}##+[ \t]+(.+)$").expect("re"));
    let deps_re = DEPS_RE.get_or_init(|| Regex::new(r"(?i)^dependencies\b").expect("re"));

    let cleaned = strip_prompt_metadata_preserving_lines(raw_prompt);
    let scan = scan_markdown_lines_and_fences(&cleaned);
    let masked = strip_inline_code_spans_preserving_lines(scan.prose_lines());

    let mut refs: HashMap<String, String> = HashMap::new();
    for item in &masked {
        if let Some(cap) = ref_def_re.captures(item.text()) {
            let target = cap
                .get(2)
                .or_else(|| cap.get(3))
                .map(|m| m.as_str())
                .unwrap_or("");
            refs.insert(normalize_key(&cap[1]), target.trim().to_string());
        }
    }

    let mut all_links: BTreeMap<String, usize> = BTreeMap::new();
    let mut upload_captured: HashSet<String> = HashSet::new();
    let mut record = |raw_value: &str, line_no: usize, is_image: bool, in_deps: bool| {
        if !is_local_svg(raw_value) {
            return;
        }
        let clean = raw_value
            .split('#')
            .next()
            .unwrap_or("")
            .split('?')
            .next()
            .unwrap_or("")
            .trim();
        if clean.is_empty() {
            return;
        }
        all_links.entry(clean.to_string()).or_insert(line_no);
        if is_image || in_deps {
            upload_captured.insert(clean.to_string());
        }
    };

    let mut in_deps = false;
    for item in &masked {
        if let Some(cap) = h2_re.captures(item.text()) {
            in_deps = deps_re.is_match(cap[1].trim());
            continue;
        }
        if ref_def_re.is_match(item.text()) {
            continue;
        }
        for cap in inline_re.captures_iter(item.text()) {
            let is_img = &cap[1] == "!";
            let target = cap
                .get(2)
                .or_else(|| cap.get(3))
                .map(|m| m.as_str())
                .unwrap_or("");
            record(target, item.line_no(), is_img, in_deps);
        }
        if !refs.is_empty() {
            for cap in ref_use_re.captures_iter(item.text()) {
                let is_img = &cap[1] == "!";
                let raw_lbl = if !cap[3].is_empty() { &cap[3] } else { &cap[2] };
                if let Some(target) = refs.get(&normalize_key(raw_lbl)) {
                    record(target, item.line_no(), is_img, in_deps);
                }
            }
            for cap in short_ref_re.captures_iter(item.text()) {
                let end = cap.get(0).map(|m| m.end()).unwrap_or(0);
                let next_ch = item.text()[end..].chars().next();
                if matches!(next_ch, Some('[' | '(' | ':')) {
                    continue;
                }
                let is_img = &cap[1] == "!";
                if let Some(target) = refs.get(&normalize_key(&cap[2])) {
                    record(target, item.line_no(), is_img, in_deps);
                }
            }
        }
    }

    (all_links, upload_captured)
}

fn decode_uri_component_lossy(raw: &str) -> String {
    let bytes = raw.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            if let Ok(hex) = std::str::from_utf8(&bytes[i + 1..i + 3]) {
                if let Ok(v) = u8::from_str_radix(hex, 16) {
                    out.push(v);
                    i += 3;
                    continue;
                }
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8(out).unwrap_or_else(|_| raw.to_string())
}

fn resolve_drawing(prompt: &str, link: &str) -> String {
    let decoded = decode_uri_component_lossy(link);
    let base_dir = posix_dirname(prompt);
    normalize_posix_path(&join_posix(base_dir, &decoded))
}

#[derive(Debug, Clone)]
enum DrawingCheck {
    Ok,
    Err {
        missing_or_case: bool,
        code: &'static str,
        part: String,
        message: String,
    },
}

pub fn collect_svg_layout_findings(
    req: &SvgLayoutRequest<'_>,
    read_cache: Option<&HashMap<String, Option<String>>>,
    stats_out: Option<&mut SvgLayoutStats>,
) -> Vec<SvgLayoutFinding> {
    if req.prompt_paths.is_some_and(|p| p.is_empty()) {
        if let Some(st) = stats_out {
            st.drawings = 0;
        }
        return Vec::new();
    }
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

    for prompt in &target_prompts {
        let Ok(raw_prompt) = read_repo_file(prompt, &policy) else {
            continue;
        };
        if !raw_prompt.to_ascii_lowercase().contains(".ui.svg") {
            continue;
        }
        if let Some(bad_comment) = find_malformed_markdown_comment(&raw_prompt) {
            findings.push(SvgLayoutFinding::new(
                prompt,
                1,
                5,
                "svg-invalid-xml",
                "svg layout",
                "warn",
                format!("SVG layout {prompt}: source: {bad_comment}"),
                format!("Fix the HTML comment syntax in {prompt}"),
            ));
        }

        let (all_links, upload_captured) = extract_svg_link_info(&raw_prompt);
        let mut resolved_by_drawing: BTreeMap<String, usize> = BTreeMap::new();
        let mut captured_drawings: HashSet<String> = HashSet::new();
        for (raw_link, line_no) in &all_links {
            let drawing = resolve_drawing(prompt, raw_link);
            resolved_by_drawing
                .entry(drawing.clone())
                .or_insert(*line_no);
            if upload_captured.contains(raw_link) {
                captured_drawings.insert(drawing);
            }
        }

        for (drawing, line_no) in resolved_by_drawing {
            let in_repo = !drawing.is_empty() && drawing != ".." && !drawing.starts_with("../");
            if in_repo {
                validated_drawings.insert(drawing.clone());
                if !captured_drawings.contains(&drawing) {
                    findings.push(SvgLayoutFinding::new(
                        prompt,
                        line_no,
                        6,
                        "svg-link-syntax",
                        "svg layout",
                        "warn",
                        format!(
                            "SVG drawing \"{drawing}\" is linked from {prompt} only via plain Markdown link outside \"## Dependencies\" (skipped by scoped uploads)"
                        ),
                        format!(
                            "Link \"{drawing}\" with image syntax `![label](...)` or list it under `## Dependencies` in {prompt}"
                        ),
                    ));
                }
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
                                part: "drawing".to_string(),
                                message: format!(
                                    "case mismatch: linked as \"{drawing}\" but Git-visible file is \"{ci}\" (fails on case-sensitive Linux CI)"
                                ),
                            }
                        } else {
                            DrawingCheck::Ok
                        }
                    } else {
                        match read_repo_file(&drawing, &policy) {
                            Ok(raw) => match validate_svg_xml(&raw) {
                                Ok(_) => DrawingCheck::Ok,
                                Err((part, msg)) => DrawingCheck::Err {
                                    missing_or_case: false,
                                    code: classify_svg_error_code(part, &msg),
                                    part: part.to_string(),
                                    message: msg,
                                },
                            },
                            Err(msg) => {
                                let is_missing = msg.contains("No such file")
                                    || msg.contains("not found")
                                    || msg.contains("os error 2")
                                    || msg.contains("ENOENT");
                                DrawingCheck::Err {
                                    missing_or_case: is_missing,
                                    code: "svg-invalid-xml",
                                    part: "drawing".to_string(),
                                    message: msg,
                                }
                            }
                        }
                    }
                } else {
                    match read_repo_file(&drawing, &policy) {
                        Ok(raw) => match validate_svg_xml(&raw) {
                            Ok(_) => DrawingCheck::Ok,
                            Err((part, msg)) => DrawingCheck::Err {
                                missing_or_case: false,
                                code: classify_svg_error_code(part, &msg),
                                part: part.to_string(),
                                message: msg,
                            },
                        },
                        Err(msg) => {
                            let is_missing = msg.contains("No such file")
                                || msg.contains("not found")
                                || msg.contains("os error 2")
                                || msg.contains("ENOENT");
                            DrawingCheck::Err {
                                missing_or_case: is_missing,
                                code: "svg-invalid-xml",
                                part: "drawing".to_string(),
                                message: msg,
                            }
                        }
                    }
                };
                check_cache.insert(drawing.clone(), res.clone());
                res
            };

            if let DrawingCheck::Err {
                missing_or_case,
                code,
                part,
                message,
            } = checked
            {
                if req.skip_missing_drawing && missing_or_case {
                    continue;
                }
                let severity = if code == "svg-invalid-viewbox" {
                    "warn"
                } else {
                    "error"
                };
                let target_path = if in_repo && !missing_or_case {
                    drawing.as_str()
                } else {
                    prompt.as_str()
                };
                let target_line = if target_path == prompt.as_str() {
                    line_no
                } else {
                    1
                };
                let fix = if code == "svg-unsafe-content" {
                    format!(
                        "Remove active scripts, event handlers, unsafe DOCTYPE/entities, or external URLs from {drawing}"
                    )
                } else if code == "svg-invalid-viewbox" {
                    format!(
                        "Set a valid finite positive viewBox (e.g. viewBox=\"0 0 800 600\") on the root <svg> in {drawing}"
                    )
                } else {
                    format!("Fix the XML syntax or drawing path in {drawing}")
                };
                findings.push(SvgLayoutFinding::new(
                    target_path,
                    target_line,
                    if severity == "error" { 4 } else { 5 },
                    code,
                    "svg layout",
                    severity,
                    format!("SVG layout {prompt} -> {drawing}: {part}: {message}"),
                    fix,
                ));
            }
        }
    }

    if let Some(st) = stats_out {
        st.drawings = validated_drawings.len();
    }
    findings
}

pub fn lint_svg_layouts(
    req: &SvgLayoutRequest<'_>,
    read_cache: Option<&HashMap<String, Option<String>>>,
    stats_out: Option<&mut SvgLayoutStats>,
) -> Vec<String> {
    let findings = collect_svg_layout_findings(
        &SvgLayoutRequest {
            skip_missing_drawing: false,
            ..*req
        },
        read_cache,
        stats_out,
    );
    let mut lines: BTreeSet<String> = BTreeSet::new();
    for f in findings {
        if f.code() == "svg-link-syntax" {
            lines.insert(format!(
                "Warning: {}: link syntax: plain Markdown link outside \"## Dependencies\" is skipped by scoped uploads (causes dependency-file-unreadable); use image syntax ![label](...) or link it under \"## Dependencies\".",
                f.detail()
            ));
        } else {
            lines.insert(format!("Warning: {}.", f.detail()));
        }
    }
    lines.into_iter().collect()
}
