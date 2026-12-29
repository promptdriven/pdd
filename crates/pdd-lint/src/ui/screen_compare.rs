// Prompt: prompts/cli/screen-compare.prompt.md

//! Pure-Rust SVG reference validation, part/order comparison, look comparison,
//! report formatting, and headless Chrome CDP `--remote-debugging-pipe` runner
//! implementing the Screen Door Readiness Protocol.

use crate::ui::screen_snapshot_js::{
    build_capture_page_expr, build_prepare_reference_expr, build_reference_snapshot_expr,
};
use crate::ui::svg_xml::is_safe_data_image;
use regex::Regex;
use serde::ser::SerializeStruct;
use serde::{Deserialize, Serialize, Serializer};
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::{self, File};
#[cfg(unix)]
use std::os::unix::io::{AsRawFd, FromRawFd, OwnedFd};
#[cfg(unix)]
use std::os::unix::process::CommandExt;
use std::path::{Component, Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::OnceLock;
use std::time::{Duration, Instant};
use url::Url;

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

const UNSAFE_SVG_ELEMENTS: &[&str] = &[
    "script",
    "foreignobject",
    "iframe",
    "object",
    "embed",
    "animate",
    "animatemotion",
    "animatetransform",
    "set",
];

const OVERALL_BROWSER_TIMEOUT: Duration = Duration::from_secs(60);
const COMMAND_TIMEOUT: Duration = Duration::from_secs(20);
const PAGE_LOAD_TIMEOUT: Duration = Duration::from_secs(15);
const TEARDOWN_CLOSE_TIMEOUT: Duration = Duration::from_secs(2);

#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct ScreenViewport {
    pub width: f64,
    pub height: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ScreenPart {
    pub kind: String,
    pub value: String,
    pub node: usize,
    #[serde(default)]
    pub ancestors: Vec<usize>,
    #[serde(default)]
    pub tokens: Option<Vec<usize>>,
    #[serde(default)]
    pub region: Option<String>,
    #[serde(rename = "box")]
    pub rect: BoundingBox,
    pub visible: bool,
}

#[derive(Debug, Clone)]
pub struct ScreenCompareReport {
    pub drawing: String,
    pub url: String,
    pub viewport: ScreenViewport,
    pub look: bool,
    pub rows: Vec<ComparisonRow>,
    pub passed: bool,
    pub exit_code: i32,
    pub outcome: Option<String>,
    pub code: Option<String>,
    pub state: Option<String>,
    pub reason: Option<String>,
    pub message: Option<String>,
}

impl ScreenCompareReport {
    /// Build a `screen-not-ready` (exit 6) report matching `0.1.54` JSON & text contracts.
    pub fn not_ready(
        drawing: impl Into<String>,
        url: impl Into<String>,
        state: impl Into<String>,
        reason: impl Into<String>,
        message: impl Into<String>,
    ) -> Self {
        Self {
            drawing: drawing.into(),
            url: url.into(),
            viewport: ScreenViewport {
                width: 0.0,
                height: 0.0,
            },
            look: false,
            rows: Vec::new(),
            passed: false,
            exit_code: 6,
            outcome: Some("not-ready".to_string()),
            code: Some("screen-not-ready".to_string()),
            state: Some(state.into()),
            reason: Some(reason.into()),
            message: Some(message.into()),
        }
    }

    pub fn is_not_ready(&self) -> bool {
        self.outcome.as_deref() == Some("not-ready")
            || self.code.as_deref() == Some("screen-not-ready")
    }
}

impl Serialize for ScreenCompareReport {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if self.is_not_ready() {
            // Exact key order required by test/screen-door-readiness.test.mjs:
            // ['drawing', 'url', 'outcome', 'code', 'state', 'reason', 'message', 'exit_code']
            let mut s = serializer.serialize_struct("ScreenCompareReport", 8)?;
            s.serialize_field("drawing", &self.drawing)?;
            s.serialize_field("url", &self.url)?;
            s.serialize_field("outcome", self.outcome.as_deref().unwrap_or("not-ready"))?;
            s.serialize_field("code", self.code.as_deref().unwrap_or("screen-not-ready"))?;
            s.serialize_field("state", self.state.as_deref().unwrap_or("unknown"))?;
            s.serialize_field("reason", self.reason.as_deref().unwrap_or("unknown"))?;
            s.serialize_field(
                "message",
                self.message
                    .as_deref()
                    .unwrap_or("The Screen is not ready."),
            )?;
            s.serialize_field("exit_code", &self.exit_code)?;
            return s.end();
        }
        // Exact key order required by test/screen-door-readiness.test.mjs:
        // ['drawing', 'url', 'viewport', (optional 'look'), 'rows', 'passed', 'exit_code']
        let count = if self.look { 7 } else { 6 };
        let mut s = serializer.serialize_struct("ScreenCompareReport", count)?;
        s.serialize_field("drawing", &self.drawing)?;
        s.serialize_field("url", &self.url)?;
        s.serialize_field("viewport", &self.viewport)?;
        if self.look {
            s.serialize_field("look", &true)?;
        }
        s.serialize_field("rows", &self.rows)?;
        s.serialize_field("passed", &self.passed)?;
        s.serialize_field("exit_code", &self.exit_code)?;
        s.end()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScreenCompareError {
    pub exit_code: i32,
    pub message: String,
}

impl ScreenCompareError {
    pub fn usage(msg: impl Into<String>) -> Self {
        Self {
            exit_code: 2,
            message: msg.into(),
        }
    }

    pub fn unavailable(msg: impl Into<String>) -> Self {
        Self {
            exit_code: 5,
            message: msg.into(),
        }
    }
}

pub fn not_ready_message(reason: &str) -> &'static str {
    match reason {
        "not-open" => {
            "Deliberately open the app before rerunning this comparison. Opening can spend AI calls."
        }
        "timeout" => {
            "The Screen did not finish its 10-second ready wait. Wait for the app to settle, then rerun."
        }
        "viewer-update-required" => {
            "Update the Prompt Interpreter Screen viewer to the supported readiness protocol, then rerun."
        }
        "surface-unavailable" => {
            "The ready Screen has no single accessible app surface. Reload or update the viewer, then rerun."
        }
        "state-read-failed" => {
            "The Screen state could not be read. Reload to read its state, then rerun."
        }
        "render-failed" => {
            "The app Screen could not render. Repair the render error, then rerun."
        }
        "action-unknown" => {
            "The action outcome is unknown. Reload for read-only reconciliation before rerunning; do not send it again."
        }
        _ => "The Screen is not ready.",
    }
}

fn format_cli_screen_error(mut err: ScreenCompareError) -> ScreenCompareError {
    let trimmed = err.message.trim();
    let body = if trimmed.is_empty() {
        "browser execution failed"
    } else {
        trimmed
    };
    if !body.starts_with("Screen comparison: ") {
        err.message = format!("Screen comparison: {body}");
    } else {
        err.message = body.to_string();
    }
    err
}

fn resolve_lexical_path(cwd: &Path, target: &str) -> PathBuf {
    let joined = if Path::new(target).is_absolute() {
        PathBuf::from(target)
    } else {
        cwd.join(target)
    };
    let mut out = PathBuf::new();
    for comp in joined.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other),
        }
    }
    out
}

/// Validate a `--screen` URL (must be http/https without embedded credentials).
pub fn validate_screen_url(raw: &str) -> Result<String, ScreenCompareError> {
    let url = Url::parse(raw.trim()).map_err(|_| {
        ScreenCompareError::usage("Screen URL must be an http/https URL without credentials.")
    })?;
    if !matches!(url.scheme(), "http" | "https")
        || !url.username().is_empty()
        || url.password().is_some()
    {
        return Err(ScreenCompareError::usage(
            "Screen URL must be an http/https URL without credentials.",
        ));
    }
    Ok(url.into())
}

fn strip_svg_comments_and_cdata(source: &str) -> Result<String, ScreenCompareError> {
    let bytes = source.as_bytes();
    let mut active = String::with_capacity(source.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i..].starts_with(b"<!--") {
            let body_start = i + 4;
            let Some(end_rel) = source[body_start..].find("-->") else {
                return Err(ScreenCompareError::usage(
                    "Malformed or nested SVG comment.",
                ));
            };
            let body = &source[body_start..body_start + end_rel];
            if body.contains("--") || body.ends_with('-') {
                return Err(ScreenCompareError::usage(
                    "Malformed or nested SVG comment.",
                ));
            }
            active.push('\n');
            i = body_start + end_rel + 3;
            continue;
        }
        if bytes[i..].starts_with(b"<![CDATA[") {
            let body_start = i + 9;
            let Some(end_rel) = source[body_start..].find("]]>") else {
                return Err(ScreenCompareError::usage("Malformed SVG drawing."));
            };
            active.push('\n');
            i = body_start + end_rel + 3;
            continue;
        }
        let ch = source[i..].chars().next().unwrap_or('\0');
        active.push(ch);
        i += ch.len_utf8();
    }
    Ok(active)
}

/// Validate SVG safety and viewport using `roxmltree` (no catastrophic regexes).
pub fn validate_svg_drawing(source: &str) -> Result<ScreenViewport, ScreenCompareError> {
    static ACTIVE_UNSAFE_RE: OnceLock<Regex> = OnceLock::new();
    static EXT_CSS_RE: OnceLock<Regex> = OnceLock::new();
    static LOCAL_URL_RE: OnceLock<Regex> = OnceLock::new();
    static DIM_RE: OnceLock<Regex> = OnceLock::new();

    if source.trim().is_empty() {
        return Err(ScreenCompareError::usage("Empty or unsafe SVG drawing."));
    }
    let active = strip_svg_comments_and_cdata(source)?;
    let active_unsafe_re = ACTIVE_UNSAFE_RE.get_or_init(|| {
        Regex::new(r"(?i)<!DOCTYPE|<!ENTITY|<\s*(?:script|foreignObject)\b|\son\w+\s*=")
            .expect("re")
    });
    if active_unsafe_re.is_match(&active) {
        return Err(ScreenCompareError::usage("Empty or unsafe SVG drawing."));
    }

    let doc = roxmltree::Document::parse(source)
        .map_err(|_| ScreenCompareError::usage("Malformed SVG drawing."))?;
    let root = doc.root_element();
    if root.tag_name().name() != "svg"
        || root.tag_name().namespace() != Some("http://www.w3.org/2000/svg")
    {
        return Err(ScreenCompareError::usage("Malformed SVG drawing."));
    }
    for child in doc.root().children() {
        if child.is_pi() {
            return Err(ScreenCompareError::usage(
                "Unsafe SVG document declarations.",
            ));
        }
    }
    let local_url_re = LOCAL_URL_RE.get_or_init(|| {
        Regex::new(r##"(?i)url\(\s*(?:'#[^)'"\s]+'|"#[^)'"\s]+"|#[^)'"\s]+)\s*\)"##).expect("re")
    });
    let ext_css_re =
        EXT_CSS_RE.get_or_init(|| Regex::new(r"(?i)\\|@import|@font-face|url\s*\(").unwrap());

    for node in doc.descendants().filter(|n| n.is_element()) {
        let name_low = node.tag_name().name().to_ascii_lowercase();
        if UNSAFE_SVG_ELEMENTS.contains(&name_low.as_str()) {
            return Err(ScreenCompareError::usage(format!(
                "Unsafe or unsupported SVG element: {}.",
                node.tag_name().name()
            )));
        }
        let mut css_parts = Vec::new();
        for attr in node.attributes() {
            let attr_name = attr.name();
            let attr_low = attr_name.to_ascii_lowercase();
            if attr_low.starts_with("on") {
                return Err(ScreenCompareError::usage(
                    "Executable or external SVG resources are not allowed.",
                ));
            }
            if matches!(attr_low.as_str(), "href" | "src") {
                let val = attr.value();
                let allowed = if attr_low == "href" && name_low == "image" {
                    is_safe_data_image(val)
                } else if attr_low == "href" {
                    val.strip_prefix('#')
                        .is_some_and(|id| !id.is_empty() && !id.chars().any(char::is_whitespace))
                } else {
                    false
                };
                if !allowed {
                    return Err(ScreenCompareError::usage(
                        "Executable or external SVG resources are not allowed.",
                    ));
                }
            }
            css_parts.push(attr.value());
        }
        if name_low == "style" {
            if let Some(t) = node.text() {
                css_parts.push(t);
            }
        }
        let css = css_parts.join(" ");
        let stripped = local_url_re.replace_all(&css, "");
        if ext_css_re.is_match(&stripped) {
            return Err(ScreenCompareError::usage(
                "External or unsupported SVG CSS resources are not allowed.",
            ));
        }
    }

    let (width, height) = if let Some(vb) = root.attribute("viewBox") {
        let vals: Vec<f64> = vb
            .split(|c: char| c.is_whitespace() || c == ',')
            .filter(|s| !s.is_empty())
            .map(|s| s.parse::<f64>().unwrap_or(f64::NAN))
            .collect();
        if vals.len() != 4 || !vals.iter().all(|v| v.is_finite()) {
            return Err(ScreenCompareError::usage("Invalid SVG viewBox."));
        }
        (vals[2], vals[3])
    } else {
        let dim_re = DIM_RE.get_or_init(|| {
            Regex::new(r"(?i)^[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?(?:px)?$").unwrap()
        });
        let parse_dim = |name: &str| -> f64 {
            let raw = root.attribute(name).unwrap_or("").trim();
            if !dim_re.is_match(raw) {
                return f64::NAN;
            }
            let stripped = raw
                .strip_suffix("px")
                .or_else(|| raw.strip_suffix("PX"))
                .unwrap_or(raw);
            stripped.parse::<f64>().unwrap_or(f64::NAN)
        };
        (parse_dim("width"), parse_dim("height"))
    };

    if !(width.is_finite() && height.is_finite() && width > 0.0 && height > 0.0) {
        return Err(ScreenCompareError::usage(
            "SVG needs a positive viewBox or numeric width/height viewport.",
        ));
    }
    Ok(ScreenViewport { width, height })
}

fn center(rect: BoundingBox) -> (f64, f64) {
    (rect.x + rect.width / 2.0, rect.y + rect.height / 2.0)
}

fn js_round(n: f64) -> i64 {
    (n + 0.5).floor() as i64
}

fn location_label(part: Option<&ScreenPart>) -> String {
    let Some(p) = part else {
        return "absent".to_string();
    };
    let (cx, cy) = center(p.rect);
    format!(
        "{} at ({}, {})",
        if p.visible {
            "visible"
        } else {
            "hidden/outside"
        },
        js_round(cx),
        js_round(cy)
    )
}

/// Compare extracted reference SVG parts against actual rendered DOM parts.
pub fn compare_parts(
    reference: &[ScreenPart],
    actual: &[ScreenPart],
    viewport: ScreenViewport,
) -> Vec<ComparisonRow> {
    let mut used: HashSet<usize> = HashSet::new();
    let mut id_matches: HashMap<&str, &ScreenPart> = HashMap::new();
    for r in reference.iter().filter(|p| p.kind == "id") {
        let hits: Vec<&ScreenPart> = actual
            .iter()
            .filter(|p| p.kind == "id" && p.value == r.value)
            .collect();
        if hits.len() == 1 {
            id_matches.insert(r.value.as_str(), hits[0]);
        }
    }

    let mut matched: Vec<Option<&ScreenPart>> = Vec::with_capacity(reference.len());
    let mut rows: Vec<ComparisonRow> = Vec::with_capacity(reference.len());

    for r in reference {
        let mut hits: Vec<&ScreenPart> = actual
            .iter()
            .filter(|p| {
                if p.kind != r.kind || p.value != r.value {
                    return false;
                }
                if r.kind == "id" {
                    return true;
                }
                let toks = p.tokens.as_deref();
                match toks {
                    Some(ts) => !ts.iter().any(|t| used.contains(t)),
                    None => !used.contains(&p.node),
                }
            })
            .collect();
        let duplicate = r.kind == "id" && hits.len() > 1;
        if r.kind == "text" {
            if let Some(region) = r.region.as_deref() {
                if let Some(enclosing) = id_matches.get(region) {
                    hits.retain(|p| {
                        p.ancestors.contains(&enclosing.node) || p.node == enclosing.node
                    });
                }
            }
            let (rx, ry) = center(r.rect);
            hits.sort_by(|a, b| {
                b.visible.cmp(&a.visible).then_with(|| {
                    let (ax, ay) = center(a.rect);
                    let (bx, by) = center(b.rect);
                    let da = ((ax - rx) / viewport.width).hypot((ay - ry) / viewport.height);
                    let db = ((bx - rx) / viewport.width).hypot((by - ry) / viewport.height);
                    da.partial_cmp(&db).unwrap_or(std::cmp::Ordering::Equal)
                })
            });
        }
        let found = hits.first().copied();
        if let Some(f) = found {
            if r.kind == "text" {
                match f.tokens.as_deref() {
                    Some(ts) => used.extend(ts.iter().copied()),
                    None => {
                        used.insert(f.node);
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
                let (rx, ry) = center(r.rect);
                let (fx, fy) = center(f.rect);
                let center_outside = (rx - fx).abs() / viewport.width > 0.15
                    || (ry - fy).abs() / viewport.height > 0.15;
                let size_outside = r.kind == "id"
                    && ((r.rect.width - f.rect.width).abs() / viewport.width > 0.15
                        || (r.rect.height - f.rect.height).abs() / viewport.height > 0.15);
                if center_outside || size_outside {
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
            expected: location_label(Some(r)),
            actual: if duplicate {
                format!("duplicate id ({} elements)", hits.len())
            } else {
                location_label(found)
            },
            status: status.to_string(),
        });
    }

    for i in 0..reference.len() {
        for j in (i + 1)..reference.len() {
            let a = &reference[i];
            let b = &reference[j];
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
            let (aax, aay) = center(aa.rect);
            let (bbx, bby) = center(bb.rect);
            let x_inv = (a.rect.x + a.rect.width + 2.0 < b.rect.x && aax > bbx)
                || (b.rect.x + b.rect.width + 2.0 < a.rect.x && aax < bbx);
            let y_inv = (a.rect.y + a.rect.height + 2.0 < b.rect.y && aay > bby)
                || (b.rect.y + b.rect.height + 2.0 < a.rect.y && aay < bby);
            if x_inv || y_inv {
                let part_j = rows[j].part.clone();
                let part_i = rows[i].part.clone();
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

/// Evaluate complete screen comparison (parts + optional look snapshot).
pub fn evaluate_screen_comparison(
    drawing: &str,
    url: &str,
    viewport: ScreenViewport,
    reference: &[ScreenPart],
    actual: &[ScreenPart],
    look: Option<(&ScreenLookSnapshot, &ScreenLookSnapshot)>,
) -> ScreenCompareReport {
    let mut rows = compare_parts(reference, actual, viewport);
    let has_look = look.is_some();
    if let Some((ref_look, act_look)) = look {
        let look_report = evaluate_screen_look(ref_look, act_look);
        rows.extend(look_report.rows);
    }
    let passed = rows.iter().all(|r| r.status == "pass");
    ScreenCompareReport {
        drawing: drawing.to_string(),
        url: url.to_string(),
        viewport,
        look: has_look,
        rows,
        passed,
        exit_code: if passed { 0 } else { 1 },
        outcome: None,
        code: None,
        state: None,
        reason: None,
        message: None,
    }
}

fn display_drawing_path(drawing_path: &str, cwd: Option<&Path>) -> String {
    if drawing_path.is_empty() {
        return String::new();
    }
    let path = Path::new(drawing_path);
    if path.is_absolute() {
        let mut dir_opt = path.parent();
        while let Some(dir) = dir_opt {
            if dir.join(".git").exists() {
                if let Ok(rel) = path.strip_prefix(dir) {
                    let s = rel.to_string_lossy().replace('\\', "/");
                    if !s.is_empty() && !s.starts_with("..") {
                        return s;
                    }
                }
                break;
            }
            dir_opt = dir.parent();
        }
        if let Some(c) = cwd {
            if let Ok(rel) = path.strip_prefix(c) {
                let s = rel.to_string_lossy().replace('\\', "/");
                if !s.is_empty() && !s.starts_with("..") {
                    return s;
                }
            }
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let trimmed = if home.len() > 1 {
            home.trim_end_matches(['/', '\\'])
        } else {
            home.as_str()
        };
        if !trimmed.is_empty() && trimmed != "/" {
            if drawing_path == trimmed {
                return "~".to_string();
            }
            if let Some(rest) = drawing_path
                .strip_prefix(&format!("{trimmed}/"))
                .or_else(|| drawing_path.strip_prefix(&format!("{trimmed}\\")))
            {
                return format!("~/{rest}");
            }
        }
    }
    drawing_path.to_string()
}

fn sanitize_table_cell(value: &str) -> String {
    static ANSI_RE: OnceLock<Regex> = OnceLock::new();
    let ansi_re = ANSI_RE.get_or_init(|| Regex::new(r"\x1b\[[0-?]*[ -/]*[@-~]").expect("re"));
    let no_ansi = ansi_re.replace_all(value, "");
    let mut out = String::with_capacity(no_ansi.len());
    let mut chars = no_ansi.chars().peekable();
    while let Some(ch) = chars.next() {
        match ch {
            '\r' | '\n' => {
                while matches!(chars.peek(), Some('\r' | '\n')) {
                    chars.next();
                }
                out.push(' ');
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7f => out.push(' '),
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '\\' => out.push_str("\\\\"),
            '|' => out.push_str("\\|"),
            other => out.push(other),
        }
    }
    out
}

/// Format a screen comparison report as Markdown table + summary line,
/// or as a single `Screen not ready (state; reason): message` line for exit 6.
pub fn format_screen_comparison(report: &ScreenCompareReport) -> String {
    if report.is_not_ready() {
        let state = report.state.as_deref().unwrap_or("unknown");
        let reason = report.reason.as_deref().unwrap_or("unknown");
        let message = report
            .message
            .as_deref()
            .unwrap_or("The Screen is not ready.");
        return format!("Screen not ready ({state}; {reason}): {message}");
    }
    let cwd = std::env::current_dir().ok();
    let has_look = report.look || report.rows.iter().any(|r| r.kind == "look");
    let note = if has_look {
        "Parts, text, regions, order and look within tolerance; pixel equivalence is not required."
    } else {
        "Parts, text, regions and order only; pass --look to also check main colors, painted boxes and spacing."
    };
    let shown_drawing = display_drawing_path(&report.drawing, cwd.as_deref());
    let passed_count = report.rows.iter().filter(|r| r.status == "pass").count();
    let mut lines = vec![
        format!(
            "Screen vs drawing ({}, {} × {})",
            sanitize_table_cell(&shown_drawing),
            report.viewport.width,
            report.viewport.height
        ),
        String::new(),
        "| Part | Kind | Expected | Actual | Status |".to_string(),
        "| --- | --- | --- | --- | --- |".to_string(),
    ];
    for row in &report.rows {
        lines.push(format!(
            "| {} | {} | {} | {} | {} |",
            sanitize_table_cell(&row.part),
            sanitize_table_cell(&row.kind),
            sanitize_table_cell(&row.expected),
            sanitize_table_cell(&row.actual),
            sanitize_table_cell(&row.status),
        ));
    }
    lines.push(String::new());
    lines.push(format!(
        "Screen vs drawing: {} ({} of {} parts pass). {}",
        if report.passed { "PASS" } else { "FAIL" },
        passed_count,
        report.rows.len(),
        note
    ));
    lines.join("\n")
}

/// Find an installed Chrome/Chromium executable from `PDD_CHROME_PATH` or `PATH`.
pub fn find_chrome_executable(env: &BTreeMap<String, String>) -> Option<PathBuf> {
    let mut candidates = Vec::new();
    if let Some(p) = env
        .get("PDD_CHROME_PATH")
        .map(String::as_str)
        .filter(|s| !s.trim().is_empty())
    {
        candidates.push(PathBuf::from(p));
    } else {
        let path_val = env.get("PATH").map(String::as_str).unwrap_or("");
        for name in [
            "google-chrome",
            "google-chrome-stable",
            "chromium",
            "chromium-browser",
        ] {
            for dir in path_val.split(':').filter(|d| !d.is_empty()) {
                candidates.push(Path::new(dir).join(name));
            }
        }
        candidates.push(PathBuf::from(
            "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
        ));
    }
    for cand in candidates {
        if let Ok(meta) = fs::metadata(&cand) {
            if is_executable_metadata(&meta) {
                return Some(cand);
            }
        }
    }
    None
}

/// Validate inputs for `pdd test --screen URL --drawing PATH [--look] [--json]`.
pub fn validate_screen_compare_inputs(
    url: &str,
    drawing_path: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<(String, PathBuf, String, ScreenViewport, PathBuf), ScreenCompareError> {
    let valid_url = validate_screen_url(url)?;
    if !drawing_path.ends_with(".ui.svg") {
        return Err(ScreenCompareError::usage(
            "Drawing must be a readable regular .ui.svg file.",
        ));
    }
    let abs_drawing = resolve_lexical_path(cwd, drawing_path);
    let meta = fs::symlink_metadata(&abs_drawing).map_err(|_| {
        ScreenCompareError::usage(format!("Cannot read SVG drawing: {drawing_path}."))
    })?;
    if !meta.file_type().is_file() {
        return Err(ScreenCompareError::usage(format!(
            "Cannot read SVG drawing: {drawing_path}."
        )));
    }
    let source = fs::read_to_string(&abs_drawing).map_err(|_| {
        ScreenCompareError::usage(format!("Cannot read SVG drawing: {drawing_path}."))
    })?;
    let viewport = validate_svg_drawing(&source)?;
    let chrome = find_chrome_executable(env).ok_or_else(|| {
        ScreenCompareError::unavailable(
            "No installed Chrome/Chromium executable found. Set PDD_CHROME_PATH to its executable path.",
        )
    })?;
    Ok((valid_url, abs_drawing, source, viewport, chrome))
}

#[derive(Debug, Deserialize)]
struct RawScreenPart {
    kind: String,
    value: String,
    node: Value,
    #[serde(default)]
    ancestors: Vec<Value>,
    #[serde(default)]
    tokens: Option<Vec<Value>>,
    #[serde(default)]
    region: Option<String>,
    #[serde(rename = "box")]
    rect: BoundingBox,
    visible: bool,
}

/// Convert browser-emitted snapshot parts (where text/control token IDs are
/// strings such as `"text:0"` or `"control:5"` and element nodes are integers)
/// into collision-free `ScreenPart` records.
pub fn decode_snapshot_parts(val: &Value) -> Vec<ScreenPart> {
    let Ok(raw_parts) = serde_json::from_value::<Vec<RawScreenPart>>(val.clone()) else {
        return Vec::new();
    };
    let mut max_int: usize = 0;
    let bump_max = |v: &Value, max_i: &mut usize| {
        if let Some(n) = v.as_u64() {
            *max_i = (*max_i).max(n as usize);
        }
    };
    for p in &raw_parts {
        bump_max(&p.node, &mut max_int);
        for a in &p.ancestors {
            bump_max(a, &mut max_int);
        }
        if let Some(ref ts) = p.tokens {
            for t in ts {
                bump_max(t, &mut max_int);
            }
        }
    }
    let mut next_str_id = max_int.saturating_add(1);
    let mut str_ids: HashMap<String, usize> = HashMap::new();
    let mut intern = |v: &Value| -> usize {
        if let Some(n) = v.as_u64() {
            return n as usize;
        }
        let key = match v {
            Value::String(s) => s.clone(),
            other => other.to_string(),
        };
        *str_ids.entry(key).or_insert_with(|| {
            let assigned = next_str_id;
            next_str_id = next_str_id.saturating_add(1);
            assigned
        })
    };

    raw_parts
        .into_iter()
        .map(|p| {
            let node = intern(&p.node);
            let ancestors = p.ancestors.iter().map(&mut intern).collect();
            let tokens = p
                .tokens
                .map(|ts| ts.iter().map(&mut intern).collect::<Vec<usize>>());
            ScreenPart {
                kind: p.kind,
                value: p.value,
                node,
                ancestors,
                tokens,
                region: p.region,
                rect: p.rect,
                visible: p.visible,
            }
        })
        .collect()
}

/// Interpret a `capturePage` return object for `notReady` vs error vs snapshot payload.
pub fn parse_not_ready_payload(
    actual: &Value,
    drawing: &str,
    url: &str,
) -> Option<ScreenCompareReport> {
    let nr = actual.get("notReady")?.as_object()?;
    let state = nr.get("state").and_then(Value::as_str).unwrap_or("unknown");
    let reason = nr
        .get("reason")
        .and_then(Value::as_str)
        .unwrap_or("unknown");
    Some(ScreenCompareReport::not_ready(
        drawing,
        url,
        state,
        reason,
        not_ready_message(reason),
    ))
}

#[cfg(unix)]
struct CdpPipe {
    writer: File,
    reader: File,
    buf: Vec<u8>,
    serial: u64,
    session_id: Option<String>,
    started: Instant,
    overall_limit: Duration,
    main_frame: Option<String>,
    document_status: u16,
    load_event_fired: bool,
}

#[cfg(unix)]
fn open_unix_pipe() -> std::io::Result<(OwnedFd, OwnedFd)> {
    let mut fds = [0i32; 2];
    if unsafe { libc::pipe(fds.as_mut_ptr()) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
    // SAFETY: `libc::pipe` succeeded and initialized both valid descriptors.
    Ok(unsafe { (OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1])) })
}

#[cfg(unix)]
fn set_nonblocking(fd: libc::c_int) -> std::io::Result<()> {
    let flags = loop {
        let rc = unsafe { libc::fcntl(fd, libc::F_GETFL) };
        if rc >= 0 {
            break rc;
        }
        let err = std::io::Error::last_os_error();
        if err.kind() != std::io::ErrorKind::Interrupted {
            return Err(err);
        }
    };
    loop {
        let rc = unsafe { libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) };
        if rc >= 0 {
            return Ok(());
        }
        let err = std::io::Error::last_os_error();
        if err.kind() != std::io::ErrorKind::Interrupted {
            return Err(err);
        }
    }
}

#[cfg(unix)]
impl CdpPipe {
    fn new(writer: File, reader: File) -> Result<Self, ScreenCompareError> {
        set_nonblocking(writer.as_raw_fd()).map_err(|err| {
            ScreenCompareError::unavailable(format!(
                "Failed to configure Chrome command pipe: {err}"
            ))
        })?;
        Ok(Self {
            writer,
            reader,
            buf: Vec::with_capacity(8192),
            serial: 0,
            session_id: None,
            started: Instant::now(),
            overall_limit: OVERALL_BROWSER_TIMEOUT,
            main_frame: None,
            document_status: 0,
            load_event_fired: false,
        })
    }

    fn handle_event(&mut self, msg: &Value) {
        let Some(method) = msg.get("method").and_then(Value::as_str) else {
            return;
        };
        if method == "Network.responseReceived" {
            let Some(params) = msg.get("params") else {
                return;
            };
            let is_doc = params.get("type").and_then(Value::as_str) == Some("Document");
            let frame_matches = self
                .main_frame
                .as_deref()
                .is_some_and(|mf| params.get("frameId").and_then(Value::as_str) == Some(mf));
            if is_doc && frame_matches {
                if let Some(status) = params
                    .pointer("/response/status")
                    .and_then(Value::as_u64)
                    .and_then(|s| u16::try_from(s).ok())
                {
                    self.document_status = status;
                }
            }
        } else if method == "Page.loadEventFired" {
            self.load_event_fired = true;
        }
    }

    fn read_frame(
        &mut self,
        cmd_deadline: Option<Instant>,
        timeout_msg: &str,
    ) -> Result<Value, ScreenCompareError> {
        let overall_deadline = self.started + self.overall_limit;
        let mut chunk = [0u8; 8192];
        loop {
            if let Some(pos) = self.buf.iter().position(|&b| b == 0) {
                let raw: Vec<u8> = self.buf.drain(..=pos).collect();
                let payload = &raw[..raw.len() - 1];
                if let Ok(parsed) = serde_json::from_slice::<Value>(payload) {
                    return Ok(parsed);
                }
                continue;
            }
            let now = Instant::now();
            if now >= overall_deadline {
                return Err(ScreenCompareError::unavailable(
                    "Screen comparison exceeded its 60 second browser limit.",
                ));
            }
            let mut remaining = overall_deadline.saturating_duration_since(now);
            if let Some(deadline) = cmd_deadline {
                if now >= deadline {
                    return Err(ScreenCompareError::unavailable(timeout_msg.to_string()));
                }
                remaining = remaining.min(deadline.saturating_duration_since(now));
            }
            let wait_ms = remaining.as_millis().clamp(1, i32::MAX as u128) as libc::c_int;
            let mut pfd = libc::pollfd {
                fd: self.reader.as_raw_fd(),
                events: libc::POLLIN,
                revents: 0,
            };
            let rc = unsafe { libc::poll(&mut pfd, 1, wait_ms) };
            if rc < 0 {
                let err = std::io::Error::last_os_error();
                if err.kind() == std::io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(ScreenCompareError::unavailable(format!(
                    "Chrome command pipe failed: {err}"
                )));
            }
            if rc == 0 {
                continue;
            }
            let n = unsafe {
                libc::read(
                    self.reader.as_raw_fd(),
                    chunk.as_mut_ptr() as *mut libc::c_void,
                    chunk.len(),
                )
            };
            if n < 0 {
                let err = std::io::Error::last_os_error();
                if err.kind() == std::io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(ScreenCompareError::unavailable(format!(
                    "Chrome command pipe failed: {err}"
                )));
            }
            if n == 0 {
                return Err(ScreenCompareError::unavailable(
                    "Chrome closed before the comparison finished.",
                ));
            }
            self.buf.extend_from_slice(&chunk[..n as usize]);
        }
    }

    fn write_all_with_deadline(
        &self,
        data: &[u8],
        cmd_deadline: Option<Instant>,
        timeout_msg: &str,
    ) -> Result<(), ScreenCompareError> {
        let overall_deadline = self.started + self.overall_limit;
        let mut written = 0usize;
        while written < data.len() {
            let now = Instant::now();
            if now >= overall_deadline {
                return Err(ScreenCompareError::unavailable(
                    "Screen comparison exceeded its 60 second browser limit.",
                ));
            }
            let mut remaining = overall_deadline.saturating_duration_since(now);
            if let Some(deadline) = cmd_deadline {
                if now >= deadline {
                    return Err(ScreenCompareError::unavailable(timeout_msg.to_string()));
                }
                remaining = remaining.min(deadline.saturating_duration_since(now));
            }
            let wait_ms = remaining.as_millis().clamp(1, i32::MAX as u128) as libc::c_int;
            let mut pfd = libc::pollfd {
                fd: self.writer.as_raw_fd(),
                events: libc::POLLOUT,
                revents: 0,
            };
            let rc = unsafe { libc::poll(&mut pfd, 1, wait_ms) };
            if rc < 0 {
                let err = std::io::Error::last_os_error();
                if err.kind() == std::io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(ScreenCompareError::unavailable(format!(
                    "Chrome command pipe failed: {err}"
                )));
            }
            if rc == 0 {
                continue;
            }
            if (pfd.revents & (libc::POLLERR | libc::POLLHUP | libc::POLLNVAL)) != 0 {
                return Err(ScreenCompareError::unavailable(
                    "Chrome closed before the comparison finished.",
                ));
            }
            let n = unsafe {
                libc::write(
                    self.writer.as_raw_fd(),
                    data[written..].as_ptr() as *const libc::c_void,
                    data.len() - written,
                )
            };
            if n < 0 {
                let err = std::io::Error::last_os_error();
                if err.kind() == std::io::ErrorKind::Interrupted
                    || err.kind() == std::io::ErrorKind::WouldBlock
                {
                    continue;
                }
                return Err(ScreenCompareError::unavailable(format!(
                    "Chrome command pipe failed: {err}"
                )));
            }
            if n == 0 {
                return Err(ScreenCompareError::unavailable(
                    "Chrome command pipe failed: zero-byte write",
                ));
            }
            written += n as usize;
        }
        Ok(())
    }

    fn send_with_timeout(
        &mut self,
        method: &str,
        params: Value,
        use_session: bool,
        cmd_timeout: Option<Duration>,
    ) -> Result<Value, ScreenCompareError> {
        let deadline = cmd_timeout.map(|d| Instant::now() + d);
        let timeout_msg = format!("Chrome timed out during {method}.");
        self.serial += 1;
        let id = self.serial;
        let mut msg = json!({ "id": id, "method": method, "params": params });
        if use_session {
            if let Some(ref sid) = self.session_id {
                msg["sessionId"] = json!(sid);
            }
        }
        let encoded = format!("{msg}\0");
        self.write_all_with_deadline(encoded.as_bytes(), deadline, &timeout_msg)?;

        loop {
            let reply = self.read_frame(deadline, &timeout_msg)?;
            self.handle_event(&reply);
            if reply.get("id").and_then(Value::as_u64) != Some(id) {
                continue;
            }
            if let Some(err) = reply
                .get("error")
                .and_then(|e| e.get("message"))
                .and_then(Value::as_str)
            {
                return Err(ScreenCompareError::unavailable(format!("Chrome: {err}")));
            }
            return Ok(reply.get("result").cloned().unwrap_or(Value::Null));
        }
    }

    fn send(
        &mut self,
        method: &str,
        params: Value,
        use_session: bool,
    ) -> Result<Value, ScreenCompareError> {
        self.send_with_timeout(method, params, use_session, Some(COMMAND_TIMEOUT))
    }

    fn evaluate(&mut self, expression: &str) -> Result<Value, ScreenCompareError> {
        let res = self.send(
            "Runtime.evaluate",
            json!({ "expression": expression, "awaitPromise": true, "returnByValue": true }),
            true,
        )?;
        if let Some(desc) = res
            .pointer("/exceptionDetails/exception/description")
            .or_else(|| res.pointer("/exceptionDetails/text"))
            .and_then(Value::as_str)
        {
            return Err(ScreenCompareError::unavailable(desc.to_string()));
        }
        Ok(res.pointer("/result/value").cloned().unwrap_or(Value::Null))
    }

    fn wait_for_load_event(&mut self, timeout: Duration) -> Result<(), ScreenCompareError> {
        let deadline = Instant::now() + timeout;
        while !self.load_event_fired {
            let msg = self.read_frame(Some(deadline), "Page load timed out.")?;
            self.handle_event(&msg);
        }
        Ok(())
    }
}

#[cfg(unix)]
fn cleanup_chrome_process(child: &mut Child, pipe: &mut Option<CdpPipe>, profile_path: &Path) {
    if let Some(mut p) = pipe.take() {
        let _ = p.send_with_timeout(
            "Browser.close",
            json!({}),
            false,
            Some(TEARDOWN_CLOSE_TIMEOUT),
        );
    }
    // Signal the confirmed isolated process group (established by `setsid()` in `pre_exec`)
    // BEFORE any `try_wait()`, while the group leader is still unreaped and `pid` cannot be
    // recycled by the kernel.
    let pid = child.id();
    if pid > 0 {
        unsafe {
            libc::kill(-(pid as libc::pid_t), libc::SIGKILL);
        }
    } else {
        let _ = child.kill();
    }
    let wait_deadline = Instant::now() + TEARDOWN_CLOSE_TIMEOUT;
    let mut reaped = false;
    let mut wait_failed = false;
    while Instant::now() < wait_deadline {
        match child.try_wait() {
            Ok(Some(_)) => {
                reaped = true;
                break;
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(20)),
            Err(_) => {
                wait_failed = true;
                break;
            }
        }
    }
    if !reaped && !wait_failed {
        let _ = child.kill();
        let _ = child.try_wait();
    }
    for attempt in 0..5 {
        if !profile_path.exists() || fs::remove_dir_all(profile_path).is_ok() {
            break;
        }
        if attempt < 4 {
            std::thread::sleep(Duration::from_millis(100));
        }
    }
}

#[cfg(unix)]
impl CdpPipe {
    fn run_session(
        &mut self,
        svg_source: &str,
        valid_url: &str,
        abs_drawing: &str,
        fallback_viewport: ScreenViewport,
        look: bool,
        full_page: bool,
    ) -> Result<ScreenCompareReport, ScreenCompareError> {
        // First reply includes cold Chrome startup; bounded only by the 60s overall guard.
        let target = self.send_with_timeout(
            "Target.createTarget",
            json!({ "url": "about:blank" }),
            false,
            None,
        )?;
        let target_id = target
            .get("targetId")
            .and_then(Value::as_str)
            .ok_or_else(|| ScreenCompareError::unavailable("Chrome returned no targetId."))?;
        let attached = self.send(
            "Target.attachToTarget",
            json!({ "targetId": target_id, "flatten": true }),
            false,
        )?;
        self.session_id = attached
            .get("sessionId")
            .and_then(Value::as_str)
            .map(String::from);
        let _ = self.send("Page.enable", json!({}), true)?;
        let _ = self.send("Runtime.enable", json!({}), true)?;
        let _ = self.send("Network.enable", json!({}), true)?;

        // 1. Parse and render the SVG reference drawing inertly under a CSP.
        let reference = self.evaluate(&build_prepare_reference_expr(svg_source))?;
        if let Some(err) = reference.get("error").and_then(Value::as_str) {
            return Err(ScreenCompareError::usage(err.to_string()));
        }
        let viewport = reference
            .get("viewport")
            .and_then(|v| serde_json::from_value::<ScreenViewport>(v.clone()).ok())
            .filter(|vp| vp.width > 0.0 && vp.height > 0.0)
            .unwrap_or(fallback_viewport);

        let _ = self.send(
            "Emulation.setDeviceMetricsOverride",
            json!({
                "width": viewport.width.ceil() as i64,
                "height": viewport.height.ceil() as i64,
                "deviceScaleFactor": 1,
                "mobile": false
            }),
            true,
        )?;
        let _ = self.evaluate("document.fonts.ready")?;

        let expected = self.evaluate(&build_reference_snapshot_expr(look))?;
        if let Some(err) = expected.get("error").and_then(Value::as_str) {
            return Err(ScreenCompareError::usage(err.to_string()));
        }
        let ref_parts = expected
            .get("parts")
            .map(decode_snapshot_parts)
            .unwrap_or_default();
        if ref_parts.is_empty() {
            return Err(ScreenCompareError::usage(
                "The SVG drawing has no visible required ids or text.",
            ));
        }
        let ref_look: ScreenLookSnapshot =
            serde_json::from_value(expected.get("look").cloned().unwrap_or(Value::Null))
                .unwrap_or_default();

        // 2. Navigate to target URL, wait for load event, and enforce HTTP status < 400.
        let frame_tree = self.send("Page.getFrameTree", json!({}), true)?;
        self.main_frame = frame_tree
            .pointer("/frameTree/frame/id")
            .and_then(Value::as_str)
            .map(String::from);
        self.document_status = 0;
        self.load_event_fired = false;

        let nav = self.send("Page.navigate", json!({ "url": valid_url }), true)?;
        if let Some(err_txt) = nav.get("errorText").and_then(Value::as_str) {
            return Err(ScreenCompareError::unavailable(format!(
                "Page navigation failed: {err_txt}"
            )));
        }
        if nav.get("isDownload").and_then(Value::as_bool) == Some(true) {
            return Err(ScreenCompareError::unavailable(
                "Page navigation failed: URL is a download",
            ));
        }
        self.wait_for_load_event(PAGE_LOAD_TIMEOUT)?;
        if self.document_status >= 400 {
            return Err(ScreenCompareError::unavailable(format!(
                "Page navigation failed: HTTP {}.",
                self.document_status
            )));
        }

        // 3. Execute Screen Door readiness wait + app-local DOM/shadow capture.
        let actual = self.evaluate(&build_capture_page_expr(
            viewport.width,
            viewport.height,
            look,
            full_page,
        ))?;
        if let Some(not_ready_report) = parse_not_ready_payload(&actual, abs_drawing, valid_url) {
            return Ok(not_ready_report);
        }
        if let Some(err) = actual.get("error").and_then(Value::as_str) {
            return Err(ScreenCompareError::unavailable(err.to_string()));
        }
        if !actual.is_object() {
            return Err(ScreenCompareError::unavailable(
                "Could not inspect the page.",
            ));
        }
        let act_parts = actual
            .get("parts")
            .map(decode_snapshot_parts)
            .unwrap_or_default();
        let act_look: ScreenLookSnapshot =
            serde_json::from_value(actual.get("look").cloned().unwrap_or(Value::Null))
                .unwrap_or_default();

        Ok(evaluate_screen_comparison(
            abs_drawing,
            valid_url,
            viewport,
            &ref_parts,
            &act_parts,
            look.then_some((&ref_look, &act_look)),
        ))
    }
}

/// Relocate Chrome CDP pipe endpoints to fd 3 (child read) and fd 4 (child write)
/// without fd-aliasing on tight fd tables (e.g. `child_w == 3` or `child_r == 4`),
/// and always clearing `FD_CLOEXEC` on fds 3 and 4 via `dup2` from fresh fds `>= 5`.
///
/// # Safety
/// Async-signal-safe: invokes only raw `libc::fcntl(F_DUPFD)`, `libc::dup2`, and `libc::close`.
/// Caller must pass valid open file descriptors owned by the current process.
#[cfg(unix)]
pub unsafe fn wire_cdp_child_fds(
    mut child_r: libc::c_int,
    mut child_w: libc::c_int,
) -> std::io::Result<()> {
    if child_r == 3 || child_r == 4 {
        let moved = libc::fcntl(child_r, libc::F_DUPFD, 5);
        if moved < 0 {
            return Err(std::io::Error::last_os_error());
        }
        libc::close(child_r);
        child_r = moved;
    }
    if child_w == 3 || child_w == 4 {
        let moved = libc::fcntl(child_w, libc::F_DUPFD, 5);
        if moved < 0 {
            return Err(std::io::Error::last_os_error());
        }
        libc::close(child_w);
        child_w = moved;
    }
    if libc::dup2(child_r, 3) < 0 || libc::dup2(child_w, 4) < 0 {
        return Err(std::io::Error::last_os_error());
    }
    libc::close(child_r);
    libc::close(child_w);
    Ok(())
}

/// Run a real headless Chrome/Chromium CDP `--remote-debugging-pipe` screen comparison.
#[cfg(unix)]
pub fn run_screen_compare(
    url: &str,
    drawing_path: &str,
    look: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<ScreenCompareReport, ScreenCompareError> {
    run_screen_compare_with_options(url, drawing_path, look, false, cwd, env)
}

#[cfg(unix)]
pub fn run_screen_compare_with_options(
    url: &str,
    drawing_path: &str,
    look: bool,
    full_page: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<ScreenCompareReport, ScreenCompareError> {
    let (valid_url, abs_drawing, svg_source, viewport, chrome) =
        validate_screen_compare_inputs(url, drawing_path, cwd, env)
            .map_err(format_cli_screen_error)?;
    let profile = tempfile::Builder::new()
        .prefix("pdd-screen-")
        .tempdir()
        .map_err(|e| {
            format_cli_screen_error(ScreenCompareError::unavailable(format!(
                "Temp profile failed: {e}"
            )))
        })?;

    let (child_r_fd, parent_w_fd) = open_unix_pipe().map_err(|_| {
        format_cli_screen_error(ScreenCompareError::unavailable(
            "Failed to open Chrome CDP pipes.",
        ))
    })?;
    let (parent_r_fd, child_w_fd) = open_unix_pipe().map_err(|_| {
        format_cli_screen_error(ScreenCompareError::unavailable(
            "Failed to open Chrome CDP pipes.",
        ))
    })?;
    set_nonblocking(parent_w_fd.as_raw_fd()).map_err(|e| {
        format_cli_screen_error(ScreenCompareError::unavailable(format!(
            "Failed to configure Chrome command pipe: {e}"
        )))
    })?;
    let child_r = child_r_fd.as_raw_fd();
    let parent_w = parent_w_fd.as_raw_fd();
    let parent_r = parent_r_fd.as_raw_fd();
    let child_w = child_w_fd.as_raw_fd();

    let mut cmd = Command::new(&chrome);
    cmd.args([
        "--headless=new",
        "--no-sandbox",
        "--disable-gpu",
        "--disable-dev-shm-usage",
        "--no-first-run",
        "--no-default-browser-check",
        "--disable-background-networking",
        "--disable-extensions",
        "--use-mock-keychain",
        "--password-store=basic",
        "--remote-debugging-pipe",
        &format!("--user-data-dir={}", profile.path().display()),
        "about:blank",
    ])
    .env_clear()
    .envs(env)
    .stdin(Stdio::null())
    .stdout(Stdio::null())
    .stderr(Stdio::null());

    unsafe {
        cmd.pre_exec(move || {
            if libc::setsid() == -1 {
                return Err(std::io::Error::last_os_error());
            }
            libc::close(parent_w);
            libc::close(parent_r);
            wire_cdp_child_fds(child_r, child_w)
        });
    }

    let mut child = cmd.spawn().map_err(|e| {
        format_cli_screen_error(ScreenCompareError::unavailable(format!(
            "Chrome could not start: {e}"
        )))
    })?;
    drop(child_r_fd);
    drop(child_w_fd);

    let mut pipe = match CdpPipe::new(File::from(parent_w_fd), File::from(parent_r_fd)) {
        Ok(pipe) => Some(pipe),
        Err(err) => {
            let mut none_pipe = None;
            cleanup_chrome_process(&mut child, &mut none_pipe, profile.path());
            return Err(format_cli_screen_error(err));
        }
    };
    let drawing_str = abs_drawing.to_string_lossy().into_owned();
    let outcome = pipe.as_mut().expect("pipe").run_session(
        &svg_source,
        &valid_url,
        &drawing_str,
        viewport,
        look,
        full_page,
    );
    cleanup_chrome_process(&mut child, &mut pipe, profile.path());
    outcome.map_err(format_cli_screen_error)
}

#[cfg(not(unix))]
pub fn run_screen_compare(
    url: &str,
    drawing_path: &str,
    look: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<ScreenCompareReport, ScreenCompareError> {
    run_screen_compare_with_options(url, drawing_path, look, false, cwd, env)
}

#[cfg(not(unix))]
pub fn run_screen_compare_with_options(
    url: &str,
    drawing_path: &str,
    _look: bool,
    _full_page: bool,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<ScreenCompareReport, ScreenCompareError> {
    let _ = validate_screen_compare_inputs(url, drawing_path, cwd, env)
        .map_err(format_cli_screen_error)?;
    Err(format_cli_screen_error(ScreenCompareError::unavailable(
        "Headless Chrome CDP pipe screen comparison requires Unix/POSIX.",
    )))
}

fn is_executable_metadata(meta: &std::fs::Metadata) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.is_file() && (meta.permissions().mode() & 0o111) != 0
    }
    #[cfg(not(unix))]
    {
        meta.is_file()
    }
}

#[cfg(all(test, unix))]
mod cdp_write_deadline_tests {
    use super::*;

    fn make_pipe() -> (File, File) {
        let mut fds = [0i32; 2];
        assert_eq!(unsafe { libc::pipe(fds.as_mut_ptr()) }, 0);
        unsafe { (File::from_raw_fd(fds[0]), File::from_raw_fd(fds[1])) }
    }

    #[test]
    fn set_nonblocking_fails_closed_on_invalid_fd() {
        assert!(set_nonblocking(-1).is_err());
    }

    #[test]
    fn stalled_cdp_write_respects_command_and_overall_deadlines() {
        let (_child_r_keep_open, parent_w) = make_pipe();
        let (parent_r, _child_w_keep_open) = make_pipe();
        let mut pipe = CdpPipe::new(parent_w, parent_r).expect("configure nonblocking pipe");
        pipe.overall_limit = Duration::from_secs(5);

        // Payload well above the kernel pipe capacity (64 KiB on Linux) so write stalls when unread.
        let huge = "x".repeat(512 * 1024);
        let t0 = Instant::now();
        let err = pipe
            .send_with_timeout(
                "Runtime.evaluate",
                json!({ "expression": huge }),
                false,
                Some(Duration::from_millis(120)),
            )
            .expect_err("stalled CDP write must time out");
        let elapsed = t0.elapsed();
        assert_eq!(err.exit_code, 5);
        assert!(
            err.message
                .contains("Chrome timed out during Runtime.evaluate."),
            "{}",
            err.message
        );
        assert!(
            elapsed < Duration::from_secs(2),
            "write timeout took too long: {elapsed:?}"
        );

        // Also enforce overall_limit when cmd_timeout is None (such as cold Target.createTarget).
        pipe.started = Instant::now();
        pipe.overall_limit = Duration::from_millis(120);
        let t1 = Instant::now();
        let overall_err = pipe
            .send_with_timeout(
                "Target.createTarget",
                json!({ "url": "x".repeat(512 * 1024) }),
                false,
                None,
            )
            .expect_err("stalled CDP write must respect overall browser limit");
        assert_eq!(overall_err.exit_code, 5);
        assert!(
            overall_err.message.contains("60 second browser limit"),
            "{}",
            overall_err.message
        );
        assert!(
            t1.elapsed() < Duration::from_secs(2),
            "overall write timeout took too long: {:?}",
            t1.elapsed()
        );
    }

    #[test]
    fn teardown_terminates_unresponsive_child_and_process_group_even_with_full_pipe() {
        let profile = tempfile::Builder::new()
            .prefix("pdd-screen-teardown-")
            .tempdir()
            .unwrap();
        let profile_path = profile.path().to_path_buf();
        let (child_r_fd, parent_w_fd) = open_unix_pipe().unwrap();
        let (parent_r_fd, child_w_fd) = open_unix_pipe().unwrap();
        let (live_r_fd, live_w_fd) = open_unix_pipe().unwrap();
        let (child_r, parent_w) = (child_r_fd.as_raw_fd(), parent_w_fd.as_raw_fd());
        let (parent_r, child_w) = (parent_r_fd.as_raw_fd(), child_w_fd.as_raw_fd());
        let live_r = live_r_fd.as_raw_fd();

        let mut cmd = Command::new("sh");
        cmd.args(["-c", "trap '' TERM; sleep 60 & exec sleep 60"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        unsafe {
            cmd.pre_exec(move || {
                if libc::setsid() == -1 {
                    return Err(std::io::Error::last_os_error());
                }
                libc::close(parent_w);
                libc::close(parent_r);
                libc::close(live_r);
                wire_cdp_child_fds(child_r, child_w)
            });
        }
        let mut child = cmd.spawn().expect("spawn mock unresponsive child");
        drop(child_r_fd);
        drop(child_w_fd);
        drop(live_w_fd);
        let pid = child.id() as libc::pid_t;

        let mut pipe = CdpPipe::new(File::from(parent_w_fd), File::from(parent_r_fd))
            .expect("configure nonblocking pipe");
        // Pre-fill the write pipe and set a tight overall limit so Browser.close hits stalled write cleanly.
        pipe.overall_limit = Duration::from_millis(120);
        let _ = pipe.write_all_with_deadline(
            &vec![b'a'; 512 * 1024],
            Some(Instant::now() + Duration::from_millis(60)),
            "prefill",
        );

        let mut pipe_opt = Some(pipe);
        let t0 = Instant::now();
        cleanup_chrome_process(&mut child, &mut pipe_opt, &profile_path);
        assert!(
            t0.elapsed() < Duration::from_secs(3),
            "cleanup took too long: {:?}",
            t0.elapsed()
        );
        assert!(
            child.try_wait().unwrap().is_some(),
            "unresponsive child must be terminated and reaped"
        );
        // Liveness pipe reaches EOF once both leader and grandchild close their inherited write-end.
        let mut pfd = libc::pollfd {
            fd: live_r_fd.as_raw_fd(),
            events: libc::POLLIN | libc::POLLHUP,
            revents: 0,
        };
        let poll_rc = unsafe { libc::poll(&mut pfd, 1, 2_000) };
        assert!(poll_rc > 0, "descendants still hold liveness pipe open");
        let mut probe = [0u8; 1];
        let read_rc = unsafe { libc::read(live_r_fd.as_raw_fd(), probe.as_mut_ptr() as *mut _, 1) };
        assert_eq!(read_rc, 0, "expected EOF on descendant liveness pipe");
        // Bounded poll for process group disappearance so asynchronous zombie reaping cannot flake.
        let pg_deadline = Instant::now() + Duration::from_secs(2);
        let mut pg_gone = false;
        while Instant::now() < pg_deadline {
            if unsafe { libc::kill(-pid, 0) != 0 } {
                pg_gone = true;
                break;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        assert!(pg_gone, "process group -{pid} should be completely gone");
        assert!(!profile_path.exists(), "disposable profile must be removed");
        // Release TempDir without panicking since profile_path was already removed.
        let _ = profile.keep();
    }
}
