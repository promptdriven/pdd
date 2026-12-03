use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::OnceLock;

#[derive(Debug, Clone)]
pub struct ScreenDef {
    pub id: String,
    pub prompt_path: String,
    pub source: String,
    pub format: String,
    pub stylesheets: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct AppMapDesignInput {
    pub path: String,
    pub stylesheets: Vec<String>,
    pub screens: Vec<ScreenDef>,
}

#[derive(Debug, Clone)]
pub struct StylesheetInput {
    pub path: String,
    pub content: Option<String>,
    pub error: Option<String>,
}

#[derive(Debug, Clone)]
pub struct PromptDesignInput {
    pub path: String,
    pub prose: String,
    pub drawings: Vec<String>,
}

fn css_classes(content: &str) -> Vec<String> {
    static STRIP_STR_CMT: OnceLock<Regex> = OnceLock::new();
    static STRIP_BLOCK: OnceLock<Regex> = OnceLock::new();
    static CLASS_RE: OnceLock<Regex> = OnceLock::new();
    let s1 = STRIP_STR_CMT
        .get_or_init(|| {
            Regex::new(r#"(?s)"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|/\*.*?\*/"#).expect("re")
        })
        .replace_all(content, " ");
    let s2 = STRIP_BLOCK
        .get_or_init(|| Regex::new(r"\{[^{}]*\}").expect("re"))
        .replace_all(&s1, " ");
    let class_re =
        CLASS_RE.get_or_init(|| Regex::new(r"\.([A-Za-z_-][A-Za-z0-9_-]*)").expect("re"));
    class_re
        .captures_iter(&s2)
        .map(|cap| cap[1].to_string())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

fn prose_names_css_class(prose: &str, class_name: &str) -> bool {
    let bytes = prose.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'-';
    let mut from = 0usize;
    while from + class_name.len() <= prose.len() {
        let Some(rel) = prose[from..].find(class_name) else {
            return false;
        };
        let idx = from + rel;
        let end = idx + class_name.len();
        let start = if idx > 0 && bytes[idx - 1] == b'.' {
            idx - 1
        } else {
            idx
        };
        let prev_ok = start == 0 || !is_id(bytes[start - 1]);
        let next_ok = end >= bytes.len() || !is_id(bytes[end]);
        if prev_ok && next_ok {
            return true;
        }
        from = idx + 1;
    }
    false
}

pub fn lint_screen_design(
    app_maps: &[AppMapDesignInput],
    stylesheets: &[StylesheetInput],
    prompts: &[PromptDesignInput],
) -> Vec<String> {
    static INLINE_STYLE_RE: OnceLock<Regex> = OnceLock::new();
    let inline_style_re =
        INLINE_STYLE_RE.get_or_init(|| Regex::new(r"(?i)\bstyle\s*=|<\s*style\b").expect("re"));

    let by_prompt: HashMap<&str, &PromptDesignInput> =
        prompts.iter().map(|p| (p.path.as_str(), p)).collect();
    let by_sheet: HashMap<&str, &StylesheetInput> =
        stylesheets.iter().map(|s| (s.path.as_str(), s)).collect();
    let mut warnings = BTreeSet::new();

    for app_map in app_maps {
        for screen in &app_map.screens {
            if screen.source != "operation" || screen.format != "html" {
                continue;
            }
            let Some(prompt) = by_prompt.get(screen.prompt_path.as_str()) else {
                continue;
            };
            if prompt.drawings.is_empty() {
                continue;
            }
            let mut sorted_drawings = prompt.drawings.clone();
            sorted_drawings.sort();
            let first_drawing = &sorted_drawings[0];

            let mut effective_sheets = Vec::new();
            let mut seen_s = HashSet::new();
            for s in app_map.stylesheets.iter().chain(screen.stylesheets.iter()) {
                if seen_s.insert(s.as_str()) {
                    effective_sheets.push(s.as_str());
                }
            }
            if effective_sheets.is_empty() {
                warnings.insert(format!(
                    "Warning: SVG layout {} -> {}: stylesheets: HTML screen \"{}\" links {} with no stylesheet in \"stylesheets\".",
                    app_map.path, prompt.path, screen.id, first_drawing
                ));
                continue;
            }

            let mut readable = true;
            let mut resolved_sheets: Vec<(&str, Vec<String>)> = Vec::new();
            for css_path in effective_sheets {
                match by_sheet.get(css_path) {
                    Some(sheet) if sheet.error.is_none() && sheet.content.is_some() => {
                        resolved_sheets.push((
                            css_path,
                            css_classes(sheet.content.as_deref().unwrap_or("")),
                        ));
                    }
                    other => {
                        readable = false;
                        let msg = other
                            .and_then(|s| s.error.as_deref())
                            .unwrap_or("stylesheet is missing or unreadable");
                        warnings.insert(format!(
                            "Warning: SVG layout {} -> {}: stylesheet: {msg}.",
                            app_map.path, css_path
                        ));
                    }
                }
            }
            if !readable {
                continue;
            }
            let Some((first_sheet_path, first_classes)) =
                resolved_sheets.iter().find(|(_, cls)| !cls.is_empty())
            else {
                continue;
            };
            let all_classes: BTreeSet<&str> = resolved_sheets
                .iter()
                .flat_map(|(_, cls)| cls.iter().map(String::as_str))
                .collect();
            let inline_styled = inline_style_re.is_match(&prompt.prose);
            let named = inline_styled
                || all_classes
                    .iter()
                    .any(|name| prose_names_css_class(&prompt.prose, name));
            if !named {
                warnings.insert(format!(
                    "Warning: SVG layout {} -> {}: stylesheet classes: HTML screen \"{}\" links {} and names no CSS class from its stylesheet (for example .{}).",
                    prompt.path, first_sheet_path, screen.id, first_drawing, first_classes[0]
                ));
            }
        }
    }

    warnings.into_iter().collect()
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct BoundingBox {
    pub x: f64,
    pub y: f64,
    pub width: f64,
    pub height: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LookBox {
    pub id: String,
    #[serde(rename = "box")]
    pub rect: BoundingBox,
    #[serde(default)]
    pub visible: bool,
    #[serde(default)]
    pub painted: bool,
    pub fill: Option<[f64; 3]>,
    pub stroke: Option<[f64; 3]>,
    #[serde(default, alias = "activeState")]
    pub active_state: bool,
    #[serde(default)]
    pub state: Option<String>,
    #[serde(default)]
    pub classes: Vec<String>,
    #[serde(default)]
    pub attributes: HashMap<String, String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ScreenLookSnapshot {
    #[serde(alias = "canvasColor")]
    pub canvas_color: Option<[f64; 3]>,
    pub boxes: Vec<LookBox>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ComparisonRow {
    pub part: String,
    pub kind: String,
    pub expected: String,
    pub actual: String,
    pub status: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct ScreenLookReport {
    pub rows: Vec<ComparisonRow>,
    pub passed: bool,
}

fn rgb_hex(c: [f64; 3]) -> String {
    format!(
        "#{:02x}{:02x}{:02x}",
        (c[0].round() as i64).clamp(0, 255),
        (c[1].round() as i64).clamp(0, 255),
        (c[2].round() as i64).clamp(0, 255),
    )
}

fn rgb_distance(a: [f64; 3], b: [f64; 3]) -> f64 {
    let dr = a[0] - b[0];
    let dg = a[1] - b[1];
    let db = a[2] - b[2];
    (dr * dr + dg * dg + db * db).sqrt()
}

fn is_active_interactive_state(hit: &LookBox) -> bool {
    static ACTIVE_VAL_RE: OnceLock<Regex> = OnceLock::new();
    static ACTIVE_CLS_RE: OnceLock<Regex> = OnceLock::new();
    let active_val = ACTIVE_VAL_RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:active|selected|current|checked|pressed|on)$").expect("re")
    });
    let active_cls = ACTIVE_CLS_RE
        .get_or_init(|| Regex::new(r"(?i)^(?:is-)?(?:active|selected|current)$").expect("re"));
    if hit.active_state {
        return true;
    }
    if hit
        .state
        .as_deref()
        .is_some_and(|s| active_val.is_match(s.trim()))
    {
        return true;
    }
    if let Some(ac) = hit
        .attributes
        .get("aria-current")
        .or_else(|| hit.attributes.get("ariaCurrent"))
    {
        let norm = ac.trim().to_ascii_lowercase();
        if !norm.is_empty() && norm != "false" {
            return true;
        }
    }
    for key in [
        "aria-selected",
        "ariaSelected",
        "aria-pressed",
        "ariaPressed",
        "aria-checked",
        "ariaChecked",
        "data-active",
        "dataActive",
        "data-selected",
        "dataSelected",
    ] {
        if hit
            .attributes
            .get(key)
            .is_some_and(|v| v.trim().eq_ignore_ascii_case("true"))
        {
            return true;
        }
    }
    if hit
        .attributes
        .get("data-state")
        .or_else(|| hit.attributes.get("dataState"))
        .is_some_and(|v| active_val.is_match(v.trim()))
    {
        return true;
    }
    hit.classes.iter().any(|c| active_cls.is_match(c.trim()))
}

pub fn evaluate_screen_look(
    reference: &ScreenLookSnapshot,
    actual: &ScreenLookSnapshot,
) -> ScreenLookReport {
    let mut rows = Vec::new();
    if let Some(ref_canvas) = reference.canvas_color {
        let expected = format!("canvas {}", rgb_hex(ref_canvas));
        let pass = actual
            .canvas_color
            .is_some_and(|ac| rgb_distance(ref_canvas, ac) <= 80.0);
        rows.push(ComparisonRow {
            part: "canvas".to_string(),
            kind: "look".to_string(),
            expected,
            actual: actual
                .canvas_color
                .map(|c| format!("canvas {}", rgb_hex(c)))
                .unwrap_or_else(|| "absent".to_string()),
            status: if pass { "pass" } else { "look" }.to_string(),
        });
    }

    for (index, r) in reference.boxes.iter().enumerate() {
        let mut spacing: Option<(char, &str, f64)> = None;
        for prev in &reference.boxes[..index] {
            let overlap_x = (r.rect.x + r.rect.width).min(prev.rect.x + prev.rect.width)
                - r.rect.x.max(prev.rect.x);
            let gap_y = r.rect.y - (prev.rect.y + prev.rect.height);
            if overlap_x > 0.0 && gap_y >= 6.0 && spacing.is_none_or(|(_, _, g)| gap_y < g) {
                spacing = Some(('y', prev.id.as_str(), gap_y));
            }
        }
        if spacing.is_none() {
            for prev in &reference.boxes[..index] {
                let overlap_y = (r.rect.y + r.rect.height).min(prev.rect.y + prev.rect.height)
                    - r.rect.y.max(prev.rect.y);
                let gap_x = r.rect.x - (prev.rect.x + prev.rect.width);
                if overlap_y > 0.0 && gap_x >= 6.0 && spacing.is_none_or(|(_, _, g)| gap_x < g) {
                    spacing = Some(('x', prev.id.as_str(), gap_x));
                }
            }
        }
        let fill_str = r
            .fill
            .map(|c| format!(" {}", rgb_hex(c)))
            .unwrap_or_default();
        let gap_str = spacing
            .map(|(_, _, g)| format!(", gap {}px", g.round() as i64))
            .unwrap_or_default();
        let expected = format!(
            "painted {}×{}{fill_str}{gap_str}",
            r.rect.width.round() as i64,
            r.rect.height.round() as i64
        );

        let hits: Vec<&LookBox> = actual.boxes.iter().filter(|b| b.id == r.id).collect();
        if hits.is_empty() {
            rows.push(ComparisonRow {
                part: format!("#{} look", r.id),
                kind: "look".to_string(),
                expected,
                actual: "absent".to_string(),
                status: "look".to_string(),
            });
            continue;
        }
        if hits.len() > 1 {
            rows.push(ComparisonRow {
                part: format!("#{} look", r.id),
                kind: "look".to_string(),
                expected,
                actual: "duplicate id".to_string(),
                status: "look".to_string(),
            });
            continue;
        }
        let hit = hits[0];
        if !hit.visible {
            rows.push(ComparisonRow {
                part: format!("#{} look", r.id),
                kind: "look".to_string(),
                expected,
                actual: "hidden/outside".to_string(),
                status: "look".to_string(),
            });
            continue;
        }

        let mut failures = Vec::new();
        if !hit.painted {
            failures.push("unpainted box".to_string());
        }
        let active_interactive = hit.painted && is_active_interactive_state(hit);
        if !active_interactive {
            if let Some(ref_fill) = r.fill {
                let differs_from_canvas = reference
                    .canvas_color
                    .is_none_or(|cc| rgb_distance(ref_fill, cc) > 12.0);
                if differs_from_canvas {
                    if let Some(hf) = hit.fill {
                        if rgb_distance(ref_fill, hf) > 90.0 {
                            failures.push(format!("color {}", rgb_hex(hf)));
                        }
                    } else if r.stroke.is_none()
                        && reference
                            .canvas_color
                            .is_none_or(|cc| rgb_distance(ref_fill, cc) > 40.0)
                    {
                        failures.push("missing fill".to_string());
                    }
                }
            }
        }
        let min_w = (r.rect.width * 0.5 - 12.0).max(12.0);
        let max_w = r.rect.width * 1.8 + 24.0;
        let min_h = (r.rect.height * 0.5 - 12.0).max(12.0);
        let max_h = r.rect.height * 1.8 + 24.0;
        if hit.rect.width < min_w
            || hit.rect.width > max_w
            || hit.rect.height < min_h
            || hit.rect.height > max_h
        {
            failures.push(format!(
                "size {}×{}",
                hit.rect.width.round() as i64,
                hit.rect.height.round() as i64
            ));
        }

        let mut actual_gap = None;
        if let Some((axis, prev_id, ref_gap)) = spacing {
            let prev_hits: Vec<&LookBox> =
                actual.boxes.iter().filter(|b| b.id == prev_id).collect();
            if prev_hits.len() == 1 && prev_hits[0].visible {
                let prev_hit = prev_hits[0];
                let ag = if axis == 'y' {
                    hit.rect.y - (prev_hit.rect.y + prev_hit.rect.height)
                } else {
                    hit.rect.x - (prev_hit.rect.x + prev_hit.rect.width)
                };
                actual_gap = Some(ag);
                if ag < (ref_gap * 0.25).min(2.0) || ag > (ref_gap * 3.0 + 24.0).max(48.0) {
                    failures.push(format!("gap {}px", ag.round() as i64));
                }
            }
        }

        let actual_desc = if !failures.is_empty() {
            failures.join("; ")
        } else {
            let hf = hit
                .fill
                .map(|c| format!(" {}", rgb_hex(c)))
                .unwrap_or_default();
            let hg = actual_gap
                .map(|g| format!(", gap {}px", g.round() as i64))
                .unwrap_or_default();
            format!(
                "painted {}×{}{hf}{hg}",
                hit.rect.width.round() as i64,
                hit.rect.height.round() as i64
            )
        };
        rows.push(ComparisonRow {
            part: format!("#{} look", r.id),
            kind: "look".to_string(),
            expected,
            actual: actual_desc,
            status: if failures.is_empty() { "pass" } else { "look" }.to_string(),
        });
    }

    let passed = rows.iter().all(|r| r.status == "pass");
    ScreenLookReport { rows, passed }
}

#[derive(Debug, Clone)]
pub struct RenderedPart {
    pub kind: String,
    pub value: String,
    pub visible: bool,
    pub rect: BoundingBox,
    pub node: usize,
    pub ancestors: Vec<usize>,
    pub region: Option<String>,
    pub tokens: Vec<usize>,
}

fn part_center(b: BoundingBox) -> (f64, f64) {
    (b.x + b.width / 2.0, b.y + b.height / 2.0)
}

fn format_part_location(part: Option<&RenderedPart>) -> String {
    match part {
        None => "absent".to_string(),
        Some(p) => {
            let (cx, cy) = part_center(p.rect);
            format!(
                "{} at ({}, {})",
                if p.visible {
                    "visible"
                } else {
                    "hidden/outside"
                },
                cx.round() as i64,
                cy.round() as i64
            )
        }
    }
}

pub fn compare_parts(
    reference: &[RenderedPart],
    actual: &[RenderedPart],
    viewport_w: f64,
    viewport_h: f64,
) -> Vec<ComparisonRow> {
    let mut used: HashSet<usize> = HashSet::new();
    let mut id_matches: HashMap<&str, &RenderedPart> = HashMap::new();
    for r in reference.iter().filter(|p| p.kind == "id") {
        let hits: Vec<&RenderedPart> = actual
            .iter()
            .filter(|p| p.kind == "id" && p.value == r.value)
            .collect();
        if hits.len() == 1 {
            id_matches.insert(r.value.as_str(), hits[0]);
        }
    }

    let mut matched: Vec<Option<&RenderedPart>> = Vec::with_capacity(reference.len());
    let mut rows: Vec<ComparisonRow> = Vec::with_capacity(reference.len());
    for r in reference {
        let mut hits: Vec<&RenderedPart> = actual
            .iter()
            .filter(|p| {
                if p.kind != r.kind || p.value != r.value {
                    return false;
                }
                if r.kind == "id" {
                    return true;
                }
                let toks = if p.tokens.is_empty() {
                    std::slice::from_ref(&p.node)
                } else {
                    p.tokens.as_slice()
                };
                !toks.iter().any(|t| used.contains(t))
            })
            .collect();
        let duplicate = r.kind == "id" && hits.len() > 1;
        if r.kind == "text" {
            if let Some(enclosing) = r.region.as_deref().and_then(|reg| id_matches.get(reg)) {
                hits.retain(|p| p.node == enclosing.node || p.ancestors.contains(&enclosing.node));
            }
            let (rx, ry) = part_center(r.rect);
            hits.sort_by(|a, b| {
                b.visible.cmp(&a.visible).then_with(|| {
                    let (ax, ay) = part_center(a.rect);
                    let (bx, by) = part_center(b.rect);
                    let da = ((ax - rx) / viewport_w).hypot((ay - ry) / viewport_h);
                    let db = ((bx - rx) / viewport_w).hypot((by - ry) / viewport_h);
                    da.partial_cmp(&db).unwrap_or(std::cmp::Ordering::Equal)
                })
            });
        }
        let found = hits.first().copied();
        if let Some(f) = found {
            if r.kind == "text" {
                if f.tokens.is_empty() {
                    used.insert(f.node);
                } else {
                    for &t in &f.tokens {
                        used.insert(t);
                    }
                }
            }
        }
        let mut status = if duplicate || found.is_none() {
            "missing"
        } else if !found.is_some_and(|f| f.visible) {
            "hidden"
        } else {
            "pass"
        };
        if status == "pass" {
            if let Some(f) = found {
                let (rx, ry) = part_center(r.rect);
                let (fx, fy) = part_center(f.rect);
                if ((rx - fx).abs() / viewport_w) > 0.15 || ((ry - fy).abs() / viewport_h) > 0.15 {
                    status = "region";
                }
            }
        }
        matched.push(found);
        rows.push(ComparisonRow {
            part: if r.kind == "id" {
                format!("#{}", r.value)
            } else {
                format!("“{}”", r.value)
            },
            kind: r.kind.clone(),
            expected: format_part_location(Some(r)),
            actual: if duplicate {
                format!("duplicate id ({} elements)", hits.len())
            } else {
                format_part_location(found)
            },
            status: status.to_string(),
        });
    }

    for i in 0..reference.len() {
        for j in (i + 1)..reference.len() {
            let (a, b) = (&reference[i], &reference[j]);
            let (Some(aa), Some(bb)) = (matched[i], matched[j]) else {
                continue;
            };
            if !aa.visible
                || !bb.visible
                || a.node == b.node
                || a.ancestors.contains(&b.node)
                || b.ancestors.contains(&a.node)
            {
                continue;
            }
            let (aax, aay) = part_center(aa.rect);
            let (bbx, bby) = part_center(bb.rect);
            let inv_x = (a.rect.x + a.rect.width + 2.0 < b.rect.x && aax > bbx)
                || (b.rect.x + b.rect.width + 2.0 < a.rect.x && aax < bbx);
            let inv_y = (a.rect.y + a.rect.height + 2.0 < b.rect.y && aay > bby)
                || (b.rect.y + b.rect.height + 2.0 < a.rect.y && aay < bby);
            if inv_x || inv_y {
                let part_i = rows[i].part.clone();
                let part_j = rows[j].part.clone();
                if rows[i].status == "pass" {
                    rows[i].status = "order".to_string();
                    rows[i]
                        .actual
                        .push_str(&format!("; order inverted with {part_j}"));
                }
                if rows[j].status == "pass" {
                    rows[j].status = "order".to_string();
                    rows[j]
                        .actual
                        .push_str(&format!("; order inverted with {part_i}"));
                }
            }
        }
    }

    rows
}

fn escape_md_cell(value: &str) -> String {
    let mut out = String::with_capacity(value.len());
    for ch in value.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '\r' | '\n' => out.push(' '),
            '\\' | '`' | '*' | '_' | '{' | '}' | '[' | ']' | '(' | ')' | '#' | '+' | '.' | '!'
            | '|' | '~' | '-' => {
                out.push('\\');
                out.push(ch);
            }
            other => out.push(other),
        }
    }
    out
}

pub fn format_screen_comparison(
    drawing: &str,
    viewport_w: f64,
    viewport_h: f64,
    rows: &[ComparisonRow],
    passed: bool,
    look: bool,
) -> String {
    let has_look = look || rows.iter().any(|r| r.kind == "look");
    let note = if has_look {
        "Parts, text, regions, order and look within tolerance; pixel equivalence is not required."
    } else {
        "Parts, text, regions and order; colors, typography and pixel equivalence require their separate comparator."
    };
    let mut lines = vec![
        format!(
            "Screen vs drawing ({}, {} × {})",
            escape_md_cell(drawing),
            viewport_w,
            viewport_h
        ),
        String::new(),
        "| Part | Kind | Expected | Actual | Status |".to_string(),
        "| --- | --- | --- | --- | --- |".to_string(),
    ];
    for row in rows {
        lines.push(format!(
            "| {} | {} | {} | {} | {} |",
            escape_md_cell(&row.part),
            escape_md_cell(&row.kind),
            escape_md_cell(&row.expected),
            escape_md_cell(&row.actual),
            escape_md_cell(&row.status)
        ));
    }
    lines.push(String::new());
    let pass_count = rows.iter().filter(|r| r.status == "pass").count();
    lines.push(format!(
        "Screen vs drawing: {} ({pass_count} of {} parts pass). {note}",
        if passed { "PASS" } else { "FAIL" },
        rows.len()
    ));
    lines.join("\n")
}
