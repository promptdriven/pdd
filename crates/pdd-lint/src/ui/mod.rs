pub mod app_map;
pub mod scenario_preflight;
pub mod screen_compare;
pub mod screen_design;
mod screen_snapshot_js;
pub mod svg_xml;

use crate::ui::app_map::{discover_test_and_app_maps, lint_app_maps, AppMapLintCtx};
use crate::ui::scenario_preflight::{lint_scenario_files, ParsedPromptMeta, ScenarioLintCtx};
use crate::ui::screen_design::PromptDesignInput;
use crate::ui::svg_xml::{markup_tokens, safe_read, validate_svg_xml};
use pdd_core::workspace::{load_workspace_policy, WorkspacePolicy};
use pdd_infra::path::{join_posix, normalize_posix_path, posix_dirname};
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::path::Path;
use std::sync::OnceLock;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SvgLayoutStats {
    pub app_maps: usize,
    pub drawings: usize,
}

fn normalize_key(text: &str) -> String {
    text.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_ascii_lowercase()
}

fn ref_def_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r#"(?m)^\s*\[([^\]]+)\]:\s*<?([^\s>]+)>?(?:\s+(?:"[^"\n]*"|'[^'\n]*'|\([^)\n]*\)))?\s*$"#)
            .expect("re")
    })
}

fn ref_defs(text: &str) -> HashMap<String, String> {
    let mut map = HashMap::new();
    for cap in ref_def_re().captures_iter(text) {
        map.insert(normalize_key(&cap[1]), cap[2].to_string());
    }
    map
}

fn strip_code_fences_only(text: &str) -> String {
    static FENCE_RE: OnceLock<Regex> = OnceLock::new();
    static CLOSE_RE: OnceLock<Regex> = OnceLock::new();
    let fence_re = FENCE_RE.get_or_init(|| Regex::new(r"^ {0,3}(`{3,}|~{3,})(.*)$").expect("re"));
    let close_re = CLOSE_RE.get_or_init(|| Regex::new(r"^ {0,3}(?:`+|~+)[ \t]*$").expect("re"));

    let normalized = text.replace("\r\n", "\n").replace('\r', "\n");
    let mut out = Vec::new();
    let mut fence: Option<(char, usize)> = None;
    for line in normalized.split('\n') {
        if let Some((fch, flen)) = fence {
            if let Some(cap) = fence_re.captures(line) {
                let m = &cap[1];
                if m.starts_with(fch) && m.len() >= flen && close_re.is_match(line) {
                    fence = None;
                }
            }
            out.push("");
            continue;
        }
        if let Some(cap) = fence_re.captures(line) {
            let m = &cap[1];
            let rest = &cap[2];
            let fch = m.chars().next().unwrap_or('`');
            if !(fch == '`' && rest.contains('`')) {
                fence = Some((fch, m.len()));
                out.push("");
                continue;
            }
        }
        out.push(line);
    }
    out.join("\n")
}

fn mask_inline_code_spans(text: &str) -> String {
    if !text.contains('`') {
        return text.to_string();
    }
    static HEADING_RE: OnceLock<Regex> = OnceLock::new();
    let heading_re = HEADING_RE.get_or_init(|| Regex::new(r"^ {0,3}#{1,6}[ \t]+").expect("re"));

    let mut out = Vec::new();
    let mut active_ticks = 0usize;
    for line in text.split('\n') {
        if line.trim().is_empty() || heading_re.is_match(line) {
            active_ticks = 0;
        }
        if active_ticks == 0 && !line.contains('`') {
            out.push(line.to_string());
            continue;
        }
        if active_ticks > 0 && !line.contains('`') {
            out.push(" ".repeat(line.chars().count()));
            continue;
        }
        let mut masked = String::with_capacity(line.len());
        let bytes = line.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if let Some(rel) = line[i..].find('`') {
                let next = i + rel;
                if next > i {
                    if active_ticks > 0 {
                        masked.push_str(&" ".repeat(line[i..next].chars().count()));
                    } else {
                        masked.push_str(&line[i..next]);
                    }
                }
                let mut j = next + 1;
                while j < bytes.len() && bytes[j] == b'`' {
                    j += 1;
                }
                let run = j - next;
                if active_ticks == 0 {
                    active_ticks = run;
                } else if run == active_ticks {
                    active_ticks = 0;
                }
                masked.push_str(&" ".repeat(run));
                i = j;
            } else {
                if active_ticks > 0 {
                    masked.push_str(&" ".repeat(line[i..].chars().count()));
                } else {
                    masked.push_str(&line[i..]);
                }
                break;
            }
        }
        out.push(masked);
    }
    out.join("\n")
}

fn extract_svg_links(text: &str, refs: &HashMap<String, String>, images_only: bool) -> Vec<String> {
    static INLINE_IMG: OnceLock<Regex> = OnceLock::new();
    static INLINE_ANY: OnceLock<Regex> = OnceLock::new();
    static REF_IMG: OnceLock<Regex> = OnceLock::new();
    static REF_ANY: OnceLock<Regex> = OnceLock::new();
    static SHORT_IMG: OnceLock<Regex> = OnceLock::new();
    static SHORT_ANY: OnceLock<Regex> = OnceLock::new();
    static SCHEME_RE: OnceLock<Regex> = OnceLock::new();

    let inline_re = if images_only {
        INLINE_IMG.get_or_init(|| {
            Regex::new(r#"!\[[^\]]*\]\(\s*(?:<([^>]+)>|([^\s)]+))(?:\s+["'][^)]*)?\)"#).expect("re")
        })
    } else {
        INLINE_ANY.get_or_init(|| {
            Regex::new(r#"!?\[[^\]]*\]\(\s*(?:<([^>]+)>|([^\s)]+))(?:\s+["'][^)]*)?\)"#)
                .expect("re")
        })
    };
    let ref_re = if images_only {
        REF_IMG.get_or_init(|| Regex::new(r"!\[([^\]]*)\]\[([^\]]*)\]").expect("re"))
    } else {
        REF_ANY.get_or_init(|| Regex::new(r"!?\[([^\]]*)\]\[([^\]]*)\]").expect("re"))
    };
    let short_re = if images_only {
        SHORT_IMG.get_or_init(|| Regex::new(r"!\[([^\]]+)\]").expect("re"))
    } else {
        SHORT_ANY.get_or_init(|| Regex::new(r"!?\[([^\]]+)\]").expect("re"))
    };
    let scheme_re = SCHEME_RE.get_or_init(|| Regex::new(r"(?i)^[a-z][a-z0-9+.-]*:").expect("re"));

    let mut found = BTreeSet::new();
    let mut consider = |raw: &str| {
        let base = raw
            .trim()
            .split('?')
            .next()
            .unwrap_or("")
            .split('#')
            .next()
            .unwrap_or("");
        if base.len() >= 7
            && base[base.len() - 7..].eq_ignore_ascii_case(".ui.svg")
            && !scheme_re.is_match(base)
        {
            found.insert(base.to_string());
        }
    };

    for cap in inline_re.captures_iter(text) {
        if let Some(m) = cap.get(1).or_else(|| cap.get(2)) {
            consider(m.as_str());
        }
    }
    for cap in ref_re.captures_iter(text) {
        let label = if !cap[2].is_empty() { &cap[2] } else { &cap[1] };
        if let Some(target) = refs.get(&normalize_key(label)) {
            consider(target);
        }
    }
    for cap in short_re.captures_iter(text) {
        let full = cap.get(0).expect("match");
        let after = &text[full.end()..];
        if after.starts_with('(') || after.starts_with('[') || after.starts_with(':') {
            continue;
        }
        if let Some(target) = refs.get(&normalize_key(&cap[1])) {
            consider(target);
        }
    }
    found.into_iter().collect()
}

fn dependencies_body(text: &str) -> String {
    static H2_RE: OnceLock<Regex> = OnceLock::new();
    static DEPS_RE: OnceLock<Regex> = OnceLock::new();
    let h2_re = H2_RE.get_or_init(|| Regex::new(r"^ {0,3}##\s+(.+)$").expect("re"));
    let deps_re = DEPS_RE.get_or_init(|| Regex::new(r"(?i)^dependencies\b").expect("re"));

    let mut in_deps = false;
    let mut out = Vec::new();
    for line in text.split('\n') {
        if let Some(cap) = h2_re.captures(line) {
            in_deps = deps_re.is_match(cap[1].trim());
            continue;
        }
        if in_deps {
            out.push(line);
        }
    }
    out.join("\n")
}

fn upload_captured_svg_links(text: &str, refs: &HashMap<String, String>) -> Vec<String> {
    let mut found = BTreeSet::new();
    for link in extract_svg_links(text, refs, true) {
        found.insert(link);
    }
    let deps = dependencies_body(text);
    if !deps.is_empty() {
        for link in extract_svg_links(&deps, refs, false) {
            found.insert(link);
        }
    }
    found.into_iter().collect()
}

fn resolve_drawing(prompt_path: &str, link: &str) -> String {
    let base_dir = posix_dirname(prompt_path);
    normalize_posix_path(&join_posix(base_dir, link))
}

fn parse_prompt_meta(raw: &str) -> ParsedPromptMeta {
    let blocks = pdd_core::prompt_meta::interface_blocks(raw);
    let iface = blocks.first().and_then(|blk| {
        let json_str = &raw[blk.json_start()..blk.json_end()];
        serde_json::from_str::<Value>(json_str)
            .ok()
            .and_then(|v| v.as_object().cloned())
    });
    let has_embedded_interface = iface.is_some();
    let has_frontmatter = pdd_core::prompt_meta::find_frontmatter_range(raw).is_some();
    let is_native_only = pdd_core::prompt_meta::is_native_only_prompt(raw);
    let prose = pdd_core::prompt_meta::strip_prompt_metadata(raw);
    ParsedPromptMeta {
        iface,
        has_embedded_interface,
        has_frontmatter,
        is_native_only,
        prose,
    }
}

fn prompt_targets(
    prose: &str,
    prompt_path: &str,
    visible_prompts: &HashSet<String>,
) -> Vec<String> {
    pdd_core::discovery::prompt_markdown_targets(prose, prompt_path, visible_prompts)
}

pub struct SvgLayoutRequest<'a> {
    pub root: &'a Path,
    pub files: &'a [String],
    pub prompt_paths: Option<&'a [String]>,
    pub app_map_paths: Option<&'a [String]>,
    pub scenario_paths: Option<&'a [String]>,
    pub tests: Option<&'a [String]>,
    pub include_short_diagnostics: bool,
    pub workspace_policy: Option<&'a WorkspacePolicy>,
}

pub fn lint_svg_layouts(req: &SvgLayoutRequest<'_>) -> Result<Vec<String>, String> {
    lint_svg_layouts_with_stats(req).map(|(warnings, _)| warnings)
}

pub fn lint_svg_layouts_with_stats(
    req: &SvgLayoutRequest<'_>,
) -> Result<(Vec<String>, SvgLayoutStats), String> {
    static DETAILS_RI_RE: OnceLock<Regex> = OnceLock::new();
    static HEADING_RI_RE: OnceLock<Regex> = OnceLock::new();
    static UI_SVG_CI_RE: OnceLock<Regex> = OnceLock::new();

    if req.prompt_paths.is_some_and(|v| v.is_empty())
        && req.app_map_paths.is_some_and(|v| v.is_empty())
        && req.scenario_paths.is_some_and(|v| v.is_empty())
        && req.tests.is_none_or(|v| v.is_empty())
    {
        return Ok((Vec::new(), SvgLayoutStats::default()));
    }

    let owned_policy;
    let policy = match req.workspace_policy {
        Some(p) => p,
        None => {
            owned_policy = load_workspace_policy(req.root).map_err(|e| e.message().to_string())?;
            &owned_policy
        }
    };
    let allowed_files: Vec<String> = req
        .files
        .iter()
        .filter(|p| policy.allows(p))
        .cloned()
        .collect();

    let details_ri = DETAILS_RI_RE.get_or_init(|| {
        Regex::new(r"(?is)<details\b[^>]*>\s*<summary[^>]*>[^\n]*Runtime interface[^\n]*</summary>.*?</details>").expect("re")
    });
    let heading_ri =
        HEADING_RI_RE.get_or_init(|| Regex::new(r"(?i)^##+ Runtime interface\b").expect("re"));
    let ui_svg_ci = UI_SVG_CI_RE.get_or_init(|| Regex::new(r"(?i)\.ui\.svg").expect("re"));

    let mut warnings: Vec<(String, String)> = Vec::new();
    let mut prompt_records: Vec<PromptDesignInput> = Vec::new();
    let mut raw_prompt_cache: HashMap<String, Result<String, String>> = HashMap::new();
    let mut drawing_check_cache: HashMap<String, Result<(), (&'static str, String)>> =
        HashMap::new();
    let mut validated_drawings: HashSet<String> = HashSet::new();

    let target_prompts: Vec<String> = match req.prompt_paths {
        Some(pp) => pp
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

    for prompt in target_prompts {
        let raw_res = raw_prompt_cache
            .entry(prompt.clone())
            .or_insert_with(|| safe_read(req.root, &prompt, Some(policy)));
        let raw = match raw_res {
            Ok(s) => s.as_str(),
            Err(err) => {
                warnings.push((
                    format!("{prompt}\0(unread)\0source\0{err}"),
                    format!("Warning: SVG layout {prompt} -> (unread): source: {err}."),
                ));
                continue;
            }
        };
        if !ui_svg_ci.is_match(raw) {
            continue;
        }
        let no_details = details_ri.replace_all(raw, "");
        let norm_details = no_details.replace("\r\n", "\n").replace('\r', "\n");
        let mut source_lines = Vec::new();
        let mut skip_ri = false;
        for l in norm_details.split('\n') {
            if heading_ri.is_match(l) {
                skip_ri = true;
                continue;
            }
            if skip_ri {
                if l.starts_with("##") && l.trim_start_matches('#').starts_with(' ') {
                    skip_ri = false;
                } else {
                    continue;
                }
            }
            source_lines.push(l);
        }
        let no_fences = strip_code_fences_only(&source_lines.join("\n"));
        let tokens = match markup_tokens(&no_fences) {
            Ok(t) => t,
            Err(err) => {
                warnings.push((
                    format!("{prompt}\0(comment)\0source\0{err}"),
                    format!("Warning: SVG layout {prompt} -> (comment): source: {err}."),
                ));
                continue;
            }
        };
        let comment_free: String = tokens
            .into_iter()
            .map(|t| if t.starts_with("<!--") { "\n" } else { t })
            .collect();
        let clean_source = mask_inline_code_spans(&comment_free);
        let prompt_refs = ref_defs(&clean_source);
        let mut raw_links = extract_svg_links(&clean_source, &prompt_refs, false);
        raw_links.sort();
        let resolved_links: Vec<String> = raw_links
            .iter()
            .map(|l| resolve_drawing(&prompt, l))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let captured_set: HashSet<String> = upload_captured_svg_links(&clean_source, &prompt_refs)
            .into_iter()
            .map(|l| resolve_drawing(&prompt, &l))
            .collect();

        let mut drawings = Vec::new();
        for drawing in &resolved_links {
            if !drawing.is_empty() && drawing != ".." && !drawing.starts_with("../") {
                validated_drawings.insert(drawing.clone());
                drawings.push(drawing.clone());
                if !captured_set.contains(drawing) {
                    let reason = "plain Markdown link outside \"## Dependencies\" is skipped by scoped uploads (causes dependency-file-unreadable); use image syntax ![label](...) or link it under \"## Dependencies\"";
                    warnings.push((
                        format!("{prompt}\0{drawing}\0link syntax\0{reason}"),
                        format!(
                            "Warning: SVG layout {prompt} -> {drawing}: link syntax: {reason}."
                        ),
                    ));
                }
            }
            let checked = drawing_check_cache
                .entry(drawing.clone())
                .or_insert_with(|| {
                    let svg_src =
                        safe_read(req.root, drawing, Some(policy)).map_err(|e| ("drawing", e))?;
                    validate_svg_xml(&svg_src).map(|_| ())
                });
            if let Err((part, msg)) = checked {
                warnings.push((
                    format!("{prompt}\0{drawing}\0{part}\0{msg}"),
                    format!("Warning: SVG layout {prompt} -> {drawing}: {part}: {msg}."),
                ));
            }
        }
        if !drawings.is_empty() {
            prompt_records.push(PromptDesignInput {
                path: prompt,
                prose: raw.to_string(),
                drawings,
            });
        }
    }

    let visible_prompt_set: HashSet<String> = allowed_files
        .iter()
        .filter(|p| p.ends_with(".prompt.md"))
        .cloned()
        .collect();
    let mut meta_cache: HashMap<String, Option<ParsedPromptMeta>> = HashMap::new();
    let mut get_meta_fn = |p: &str| -> Option<ParsedPromptMeta> {
        if let Some(cached) = meta_cache.get(p) {
            return cached.clone();
        }
        let raw_res = raw_prompt_cache
            .entry(p.to_string())
            .or_insert_with(|| safe_read(req.root, p, Some(policy)));
        let meta = raw_res.as_ref().ok().map(|s| parse_prompt_meta(s));
        meta_cache.insert(p.to_string(), meta.clone());
        meta
    };

    let prompt_filter: Option<HashSet<String>> =
        req.prompt_paths.map(|pp| pp.iter().cloned().collect());
    let app_map_filter: Option<HashSet<String>> =
        req.app_map_paths.map(|ap| ap.iter().cloned().collect());
    let scenario_filter: Option<HashSet<String>> =
        req.scenario_paths.map(|sp| sp.iter().cloned().collect());
    let test_filter: Option<HashSet<String>> = req.tests.map(|t| t.iter().cloned().collect());

    let discovered = discover_test_and_app_maps(&allowed_files, policy, |p| {
        safe_read(req.root, p, Some(policy))
    });

    let inspected_app_maps = lint_app_maps(
        AppMapLintCtx {
            prompt_records: &prompt_records,
            prompt_filter: prompt_filter.as_ref(),
            app_map_filter: app_map_filter.as_ref(),
            discovered: &discovered,
            read_file: |p: &str| safe_read(req.root, p, Some(policy)),
            prompt_exists: |pp: &str| {
                if !pp.ends_with(".prompt.md") {
                    return false;
                }
                if !visible_prompt_set.is_empty() {
                    return visible_prompt_set.contains(pp);
                }
                safe_read(req.root, pp, Some(policy)).is_ok()
            },
            prompt_declares_op: |pp: &str, op: &str| {
                if op.trim().is_empty() {
                    return false;
                }
                let Some(meta) = get_meta_fn(pp) else {
                    return false;
                };
                if meta.has_embedded_interface {
                    if let Some(entries) = meta
                        .iface
                        .as_ref()
                        .and_then(|i| i.get("entries"))
                        .and_then(Value::as_array)
                    {
                        return entries
                            .iter()
                            .any(|e| e.get("operation").and_then(Value::as_str) == Some(op));
                    }
                }
                true
            },
        },
        &mut warnings,
    );

    for vp in &visible_prompt_set {
        let _ = get_meta_fn(vp);
    }

    let collect_closure = |start: &str| -> HashSet<String> {
        let mut visited = HashSet::new();
        let mut queue = VecDeque::new();
        queue.push_back(start.to_string());
        while let Some(cur) = queue.pop_front() {
            if cur.is_empty() || !visible_prompt_set.contains(&cur) || !visited.insert(cur.clone())
            {
                continue;
            }
            let Some(Some(meta)) = meta_cache.get(&cur) else {
                continue;
            };
            if let Some(calls) = meta
                .iface
                .as_ref()
                .and_then(|i| i.get("calls"))
                .and_then(Value::as_array)
            {
                for call in calls {
                    if let Some(t) = call.get("target").and_then(Value::as_str) {
                        queue.push_back(t.to_string());
                    }
                }
            }
            if !meta.has_embedded_interface || meta.has_frontmatter {
                for t in prompt_targets(&meta.prose, &cur, &visible_prompt_set) {
                    queue.push_back(t);
                }
            }
        }
        visited
    };

    lint_scenario_files(
        ScenarioLintCtx {
            files: &allowed_files,
            policy,
            prompt_filter: prompt_filter.as_ref(),
            scenario_filter: scenario_filter.as_ref(),
            test_filter: test_filter.as_ref(),
            include_short_diagnostics: req.include_short_diagnostics,
            visible_prompt_set: &visible_prompt_set,
            discovered: &discovered,
            read_file: |p: &str| safe_read(req.root, p, Some(policy)),
            meta_cache: &meta_cache,
            collect_closure,
        },
        &mut warnings,
    );

    warnings.sort_by(|a, b| a.0.cmp(&b.0));
    let mut seen_text = HashSet::new();
    let mut out = Vec::new();
    for (_, text) in warnings {
        if seen_text.insert(text.clone()) {
            out.push(text);
        }
    }
    Ok((
        out,
        SvgLayoutStats {
            app_maps: inspected_app_maps,
            drawings: validated_drawings.len(),
        },
    ))
}
