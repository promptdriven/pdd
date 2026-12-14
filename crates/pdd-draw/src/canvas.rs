// Prompt: prompts/cli/prompt-draw.prompt.md

//! Colour tokens (light/dark), CSS class mapping, contrast checks, and SVG Canvas
//! matching `render_prompt_svg_v52.py` §4.

use crate::metrics::{stw, tw, StyledRun, MONO, SANS};
use regex::Regex;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

pub const W: f64 = 920.0;
pub const W_MAX: f64 = 1120.0;
pub const PAD: f64 = 20.0;
pub const X0: f64 = PAD;
pub const X1: f64 = W - PAD;
pub const CW: f64 = X1 - X0;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Theme {
    Auto,
    Light,
    Dark,
}

impl Theme {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "auto" => Some(Self::Auto),
            "light" => Some(Self::Light),
            "dark" => Some(Self::Dark),
            _ => None,
        }
    }
}

struct PaletteData {
    pal: BTreeMap<&'static str, (&'static str, &'static str)>,
    cls_f: BTreeMap<&'static str, String>,
    cls_s: BTreeMap<&'static str, String>,
}

fn palette() -> &'static PaletteData {
    static DATA: OnceLock<PaletteData> = OnceLock::new();
    DATA.get_or_init(|| {
        let mut pal: BTreeMap<&'static str, (&'static str, &'static str)> = BTreeMap::from([
            ("canvas", ("#F8FAFC", "#0D1117")),
            ("surface", ("#FFFFFF", "#161B22")),
            ("line", ("#E2E8F0", "#30363D")),
            ("line2", ("#CBD5E1", "#3D444D")),
            ("ink", ("#0F172A", "#F0F6FC")),
            ("body", ("#334155", "#C9D1D9")),
            ("muted", ("#475569", "#9DA7B3")),
            ("faint", ("#64748B", "#8B949E")),
            ("bar", ("#0F172A", "#262C36")),
            ("bar_ink", ("#FFFFFF", "#F0F6FC")),
            ("bar_muted", ("#A5B4C8", "#9DA7B3")),
            ("indigo", ("#4F46E5", "#818CF8")),
            ("indigo_t", ("#4338CA", "#A5B4FC")),
            ("indigo_bg", ("#EEF2FF", "#1E1B4B")),
            ("slate", ("#475569", "#9DA7B3")),
            ("slate_t", ("#334155", "#C9D1D9")),
            ("slate_bg", ("#F1F5F9", "#1C2128")),
            // C tone
            ("C_arrow", ("#0D9488", "#2DD4BF")),
            ("C_badge", ("#0F766E", "#2DD4BF")),
            ("C_on", ("#FFFFFF", "#042F2E")),
            ("C_fill", ("#F0FDFA", "#0C2726")),
            ("C_line", ("#99F6E4", "#115E59")),
            ("C_text", ("#115E59", "#5EEAD4")),
            // P tone
            ("P_arrow", ("#2563EB", "#60A5FA")),
            ("P_badge", ("#2563EB", "#60A5FA")),
            ("P_on", ("#FFFFFF", "#0B1F47")),
            ("P_fill", ("#EFF6FF", "#0F1E3A")),
            ("P_line", ("#BFDBFE", "#1E3A8A")),
            ("P_text", ("#1E40AF", "#93C5FD")),
            // E tone
            ("E_arrow", ("#7C3AED", "#A78BFA")),
            ("E_badge", ("#7C3AED", "#A78BFA")),
            ("E_on", ("#FFFFFF", "#1E1040")),
            ("E_fill", ("#F5F3FF", "#1F1638")),
            ("E_line", ("#DDD6FE", "#4C1D95")),
            ("E_text", ("#5B21B6", "#C4B5FD")),
            // S tone
            ("S_arrow", ("#D97706", "#FBBF24")),
            ("S_badge", ("#B45309", "#FBBF24")),
            ("S_on", ("#FFFFFF", "#451A03")),
            ("S_fill", ("#FFFBEB", "#2A1F0A")),
            ("S_line", ("#FDE68A", "#78350F")),
            ("S_text", ("#92400E", "#FCD34D")),
            // X tone
            ("X_arrow", ("#64748B", "#8B949E")),
            ("X_badge", ("#475569", "#9DA7B3")),
            ("X_on", ("#FFFFFF", "#0D1117")),
            ("X_fill", ("#F1F5F9", "#1C2128")),
            ("X_line", ("#CBD5E1", "#3D444D")),
            ("X_text", ("#334155", "#C9D1D9")),
            // R tone
            ("R_arrow", ("#E11D48", "#FB7185")),
            ("R_badge", ("#BE123C", "#FB7185")),
            ("R_on", ("#FFFFFF", "#4C0519")),
            ("R_fill", ("#FFF1F2", "#2A1016")),
            ("R_line", ("#FECDD3", "#6B1D2C")),
            ("R_text", ("#9F1239", "#FDA4AF")),
            // Structured I/O table surface tokens (prefixed `tbl_` so they sort after all
            // existing tokens in BTreeMap and never shift CSS class names on plain cards).
            ("tbl_in_a", ("#F8FAFC", "#161B22")),
            ("tbl_in_b", ("#F1F5F9", "#1C2128")),
            ("tbl_in_hdr", ("#E8EEF5", "#212832")),
            ("tbl_in_sub", ("#EEF3F9", "#19202A")),
            ("tbl_out_b", ("#F8FAFC", "#1B212A")),
            ("tbl_out_hdr", ("#F1F5F9", "#1F2630")),
            ("tbl_out_sub", ("#F4F7FB", "#181F28")),
        ]);
        let digits: Vec<char> = "0123456789abcdefghijklmnopqrstuvwxyz".chars().collect();
        let mut cls_f = BTreeMap::new();
        let mut cls_s = BTreeMap::new();
        for (i, &t) in pal.keys().enumerate() {
            let mut code = String::new();
            if i >= 36 {
                code.push(digits[i / 36]);
            }
            code.push(digits[i % 36]);
            cls_f.insert(t, format!("f{code}"));
            cls_s.insert(t, format!("s{code}"));
        }
        let _ = &mut pal;
        PaletteData { pal, cls_f, cls_s }
    })
}

pub fn pal_color(token: &str, dark: bool) -> &'static str {
    let pair = palette()
        .pal
        .get(token)
        .unwrap_or_else(|| panic!("unknown colour token: {token}"));
    if dark {
        pair.1
    } else {
        pair.0
    }
}

pub fn cls_name(kind: char, token: &str) -> &'static str {
    let p = palette();
    let map = if kind == 'f' { &p.cls_f } else { &p.cls_s };
    map.get(token)
        .unwrap_or_else(|| panic!("unknown colour token: {token}"))
        .as_str()
}

pub fn esc(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

pub fn fmt_num(v: f64) -> String {
    let v = if v.abs() < 1e-12 { 0.0 } else { v };
    let s = format!("{v:.2}");
    let s = s.trim_end_matches('0');
    let s = s.trim_end_matches('.');
    if s.is_empty() || s == "-0" {
        "0".to_string()
    } else {
        s.to_string()
    }
}

pub fn luminance(hexcolor: &str) -> f64 {
    let h = hexcolor.trim_start_matches('#');
    let mut out = [0.0f64; 3];
    for (idx, off) in [0usize, 2, 4].into_iter().enumerate() {
        let c = u8::from_str_radix(&h[off..off + 2], 16).unwrap_or(0) as f64 / 255.0;
        out[idx] = if c <= 0.03928 {
            c / 12.92
        } else {
            ((c + 0.055) / 1.055).powf(2.4)
        };
    }
    0.2126 * out[0] + 0.7152 * out[1] + 0.0722 * out[2]
}

pub fn contrast(a: &str, b: &str) -> f64 {
    let la = luminance(a);
    let lb = luminance(b);
    let (hi, lo) = if la >= lb { (la, lb) } else { (lb, la) };
    (hi + 0.05) / (lo + 0.05)
}

pub fn flow_point(x1: f64, y1: f64, x2: f64, y2: f64, t: f64) -> (f64, f64) {
    let xm = (x1 + x2) / 2.0;
    let u = 1.0 - t;
    (
        u.powi(3) * x1 + 3.0 * u * t * xm + t.powi(3) * x2,
        y1 + (y2 - y1) * (3.0 * t * t - 2.0 * t.powi(3)),
    )
}

pub fn crossings(flows: &[Vec<(f64, f64)>]) -> usize {
    fn side(a: (f64, f64), b: (f64, f64), c: (f64, f64)) -> f64 {
        (b.0 - a.0) * (c.1 - a.1) - (b.1 - a.1) * (c.0 - a.0)
    }
    fn near(a: (f64, f64), b: (f64, f64)) -> bool {
        (a.0 - b.0).abs() < 1.0 && (a.1 - b.1).abs() < 1.0
    }
    let mut count = 0usize;
    for i in 0..flows.len() {
        for j in (i + 1)..flows.len() {
            let p = &flows[i];
            let q = &flows[j];
            if p.is_empty() || q.is_empty() {
                continue;
            }
            if near(p[0], q[0]) || near(*p.last().unwrap(), *q.last().unwrap()) {
                continue;
            }
            let mut hit = false;
            'outer: for a_win in p.windows(2) {
                for b_win in q.windows(2) {
                    let (a, b) = (a_win[0], a_win[1]);
                    let (c, d) = (b_win[0], b_win[1]);
                    if side(a, b, c) * side(a, b, d) < -1e-9
                        && side(c, d, a) * side(c, d, b) < -1e-9
                    {
                        hit = true;
                        break 'outer;
                    }
                }
            }
            if hit {
                count += 1;
            }
        }
    }
    count
}

#[derive(Debug, Clone)]
struct TextRec {
    x: f64,
    y: f64,
    w: f64,
    h: f64,
    lim: (f64, f64),
    text: String,
}

#[derive(Debug, Clone)]
pub struct BoxRec {
    x: f64,
    y: f64,
    w: f64,
    h: f64,
    label: String,
}

impl BoxRec {
    pub fn new(x: f64, y: f64, w: f64, h: f64, label: impl Into<String>) -> Self {
        Self {
            x,
            y,
            w,
            h,
            label: label.into(),
        }
    }
}

#[derive(Debug, Clone)]
struct PillRec {
    x: f64,
    y: f64,
    w: f64,
    h: f64,
    label: String,
    parent: BoxRec,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct GroupKey {
    mono: bool,
    size_bits: u64,
    bold: bool,
    fill: String,
    anchor: &'static str,
    spacing_bits: u64,
}

fn norm_bits(v: f64) -> u64 {
    if v == 0.0 {
        0.0f64.to_bits()
    } else {
        v.to_bits()
    }
}

pub struct Canvas {
    width: f64,
    shapes: Vec<String>,
    groups: Vec<(GroupKey, Vec<(String, TextRec)>)>,
    rects: Vec<(f64, f64, f64, f64)>,
    blocks: Vec<BoxRec>,
    problems: Vec<String>,
    used: BTreeSet<(char, String)>,
    theme: Theme,
    texts: Vec<TextRec>,
    strokes: BTreeMap<String, Vec<String>>,
    heads: BTreeMap<String, BTreeSet<String>>,
    dots: Vec<(f64, f64, String)>,
    arrows: Vec<(Vec<(f64, f64)>, String)>,
    pills: Vec<PillRec>,
    flows: Vec<Vec<(f64, f64)>>,
}

impl Canvas {
    pub fn new(theme: Theme) -> Self {
        Self::with_width(theme, W)
    }

    pub fn with_width(theme: Theme, width: f64) -> Self {
        Self {
            width,
            shapes: Vec::new(),
            groups: Vec::new(),
            rects: Vec::new(),
            blocks: Vec::new(),
            problems: Vec::new(),
            used: BTreeSet::new(),
            theme,
            texts: Vec::new(),
            strokes: BTreeMap::new(),
            heads: BTreeMap::new(),
            dots: Vec::new(),
            arrows: Vec::new(),
            pills: Vec::new(),
            flows: Vec::new(),
        }
    }

    pub fn width(&self) -> f64 {
        self.width
    }

    pub fn cls(&mut self, fill: Option<&str>, stroke: Option<&str>) -> String {
        let mut out = Vec::new();
        for (kind, token) in [('f', fill), ('s', stroke)] {
            if let Some(t) = token {
                self.used.insert((kind, t.to_string()));
                out.push(cls_name(kind, t));
            }
        }
        format!(" class=\"{}\"", out.join(" "))
    }

    pub fn block(&mut self, x: f64, y: f64, w: f64, h: f64, label: impl Into<String>) {
        self.blocks.push(BoxRec {
            x,
            y,
            w,
            h,
            label: label.into(),
        });
    }

    pub fn pill(
        &mut self,
        x: f64,
        y: f64,
        w: f64,
        h: f64,
        label: impl Into<String>,
        parent: BoxRec,
    ) {
        self.pills.push(PillRec {
            x,
            y,
            w,
            h,
            label: label.into(),
            parent,
        });
    }

    #[allow(clippy::too_many_arguments)]
    pub fn rect(
        &mut self,
        x: f64,
        y: f64,
        w: f64,
        h: f64,
        rx: f64,
        fill: Option<&str>,
        stroke: Option<&str>,
        opacity: Option<f64>,
    ) {
        let mut a = format!(
            "x=\"{}\" y=\"{}\" width=\"{}\" height=\"{}\"",
            fmt_num(x),
            fmt_num(y),
            fmt_num(w),
            fmt_num(h)
        );
        if rx != 0.0 {
            a.push_str(&format!(" rx=\"{}\"", fmt_num(rx)));
        }
        if fill.is_none() {
            a.push_str(" fill=\"none\"");
        }
        a.push_str(&self.cls(fill, stroke));
        if let Some(op) = opacity {
            a.push_str(&format!(" opacity=\"{}\"", fmt_num(op)));
        }
        self.shapes.push(format!("<rect {a}/>"));
        self.rects.push((x, y, w, h));
    }

    pub fn top_round(&mut self, x: f64, y: f64, w: f64, h: f64, r: f64, fill: &str) {
        let r = r.min(h / 2.0).min(w / 2.0);
        let d = format!(
            "M{} {}V{}A{} {} 0 0 1 {} {}H{}A{} {} 0 0 1 {} {}V{}Z",
            fmt_num(x),
            fmt_num(y + h),
            fmt_num(y + r),
            fmt_num(r),
            fmt_num(r),
            fmt_num(x + r),
            fmt_num(y),
            fmt_num(x + w - r),
            fmt_num(r),
            fmt_num(r),
            fmt_num(x + w),
            fmt_num(y + r),
            fmt_num(y + h),
        );
        let cls = self.cls(Some(fill), None);
        self.shapes.push(format!("<path d=\"{d}\"{cls}/>"));
    }

    pub fn bottom_round(&mut self, x: f64, y: f64, w: f64, h: f64, r: f64, fill: &str) {
        let r = r.min(h / 2.0).min(w / 2.0);
        let d = format!(
            "M{} {}H{}V{}A{} {} 0 0 1 {} {}H{}A{} {} 0 0 1 {} {}Z",
            fmt_num(x),
            fmt_num(y),
            fmt_num(x + w),
            fmt_num(y + h - r),
            fmt_num(r),
            fmt_num(r),
            fmt_num(x + w - r),
            fmt_num(y + h),
            fmt_num(x + r),
            fmt_num(r),
            fmt_num(r),
            fmt_num(x),
            fmt_num(y + h - r),
        );
        let cls = self.cls(Some(fill), None);
        self.shapes.push(format!("<path d=\"{d}\"{cls}/>"));
    }

    pub fn line(&mut self, x1: f64, y1: f64, x2: f64, y2: f64, stroke: &str) {
        let cls = self.cls(None, Some(stroke));
        self.shapes.push(format!(
            "<line x1=\"{}\" y1=\"{}\" x2=\"{}\" y2=\"{}\"{cls}/>",
            fmt_num(x1),
            fmt_num(y1),
            fmt_num(x2),
            fmt_num(y2)
        ));
    }

    pub fn circle(&mut self, x: f64, y: f64, r: f64, fill: &str) {
        let cls = self.cls(Some(fill), None);
        self.shapes.push(format!(
            "<circle cx=\"{}\" cy=\"{}\" r=\"{}\"{cls}/>",
            fmt_num(x),
            fmt_num(y),
            fmt_num(r)
        ));
    }

    #[allow(clippy::too_many_arguments)]
    pub fn flow(
        &mut self,
        x1: f64,
        y1: f64,
        x2: f64,
        y2: f64,
        color: &str,
        head: bool,
        dot: bool,
        label: impl Into<String>,
    ) {
        assert!(x2 > x1);
        let xe = x2 - if head { 7.0 } else { 0.0 };
        let xm = (x1 + xe) / 2.0;
        let d = if (y2 - y1).abs() < 0.5 {
            format!("M{} {}H{}", fmt_num(x1), fmt_num(y1), fmt_num(xe))
        } else {
            format!(
                "M{} {}C{} {} {} {} {} {}",
                fmt_num(x1),
                fmt_num(y1),
                fmt_num(xm),
                fmt_num(y1),
                fmt_num(xm),
                fmt_num(y2),
                fmt_num(xe),
                fmt_num(y2)
            )
        };
        self.strokes.entry(color.to_string()).or_default().push(d);
        if head {
            self.heads
                .entry(color.to_string())
                .or_default()
                .insert(format!("M{} {}l-8 -5v10z", fmt_num(x2), fmt_num(y2)));
        }
        if dot {
            self.dots.push((x1, y1, color.to_string()));
        }
        let pts: Vec<(f64, f64)> = (0..=24)
            .map(|k| flow_point(x1, y1, xe, y2, k as f64 / 24.0))
            .collect();
        self.arrows.push((pts.clone(), label.into()));
        self.flows.push(pts);
    }

    pub fn down(
        &mut self,
        x: f64,
        y1: f64,
        y2: f64,
        color: &str,
        head: bool,
        label: impl Into<String>,
    ) {
        assert!(y2 > y1);
        let ye = y2 - if head { 7.0 } else { 0.0 };
        self.strokes
            .entry(color.to_string())
            .or_default()
            .push(format!("M{} {}V{}", fmt_num(x), fmt_num(y1), fmt_num(ye)));
        if head {
            self.heads
                .entry(color.to_string())
                .or_default()
                .insert(format!("M{} {}l-5 -8h10z", fmt_num(x), fmt_num(y2)));
        }
        self.dots.push((x, y1, color.to_string()));
        if !head {
            self.dots.push((x, y2, color.to_string()));
        }
        let pts: Vec<(f64, f64)> = (0..=8)
            .map(|k| (x, y1 + (y2 - y1) * k as f64 / 8.0))
            .collect();
        self.arrows.push((pts, label.into()));
    }

    fn push_group(&mut self, key: GroupKey, elem: String, rec: TextRec) {
        if let Some((_, items)) = self.groups.iter_mut().find(|(k, _)| *k == key) {
            items.push((elem, rec));
        } else {
            self.groups.push((key, vec![(elem, rec)]));
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn text(
        &mut self,
        x: f64,
        y: f64,
        s: &str,
        size: f64,
        fill: &str,
        bg: &str,
        mono: bool,
        bold: bool,
        anchor: &'static str,
        spacing: f64,
        lim: Option<(f64, f64)>,
    ) -> f64 {
        if s.is_empty() {
            return 0.0;
        }
        let width = tw(s, size, mono, bold, spacing);
        for (dark, name) in [(false, "light"), (true, "dark")] {
            let ratio = contrast(pal_color(fill, dark), pal_color(bg, dark));
            if ratio < 4.5 {
                self.problems.push(format!(
                    "contrast {ratio:.2} in {name} theme for {s:?} ({fill} on {bg})"
                ));
            }
        }
        self.used.insert(('f', fill.to_string()));
        let left = match anchor {
            "end" => x - width,
            "middle" => x - width / 2.0,
            _ => x,
        };
        let rec = TextRec {
            x: left,
            y: y - 0.78 * size,
            w: width,
            h: size,
            lim: lim.unwrap_or((PAD, self.width - PAD)),
            text: s.to_string(),
        };
        let elem = format!(
            "<text x=\"{}\" y=\"{}\">{}</text>",
            fmt_num(x),
            fmt_num(y),
            esc(s)
        );
        self.push_group(
            GroupKey {
                mono,
                size_bits: norm_bits(size),
                bold,
                fill: fill.to_string(),
                anchor,
                spacing_bits: norm_bits(spacing),
            },
            elem,
            rec,
        );
        width
    }

    pub fn rich(&mut self, x: f64, y: f64, runs: &[StyledRun], bg: &str, lim: Option<(f64, f64)>) {
        if runs.is_empty() {
            return;
        }
        let r0 = &runs[0];
        let mono0 = r0.style.mono;
        let bold0 = r0.style.bold;
        let mut body = esc(&r0.text);
        let mut full = r0.text.clone();
        for run in &runs[1..] {
            let mono = run.style.mono;
            let bold = run.style.bold;
            let mut a = format!(" font-size=\"{}\"", fmt_num(run.style.size));
            if mono != mono0 {
                a = format!(" font-family=\"{}\"{a}", if mono { MONO } else { SANS });
            }
            if bold != bold0 {
                a.push_str(&format!(
                    " font-weight=\"{}\"",
                    if bold { 700 } else { 400 }
                ));
            }
            body.push_str(&format!(
                "<tspan{a} class=\"{}\"> {}</tspan>",
                cls_name('f', &run.style.fill),
                esc(&run.text)
            ));
            full.push(' ');
            full.push_str(&run.text);
        }
        for run in runs {
            self.used.insert(('f', run.style.fill.clone()));
            for (dark, name) in [(false, "light"), (true, "dark")] {
                if contrast(pal_color(&run.style.fill, dark), pal_color(bg, dark)) < 4.5 {
                    self.problems.push(format!(
                        "contrast in {name} theme for {:?} ({} on {bg})",
                        run.text, run.style.fill
                    ));
                }
            }
        }
        let last = runs.last().unwrap();
        let width = last.x + stw(&last.text, &last.style);
        let rec = TextRec {
            x,
            y: y - 0.78 * r0.style.size,
            w: width,
            h: r0.style.size,
            lim: lim.unwrap_or((PAD, self.width - PAD)),
            text: full,
        };
        let elem = format!(
            "<text x=\"{}\" y=\"{}\">{body}</text>",
            fmt_num(x),
            fmt_num(y)
        );
        self.push_group(
            GroupKey {
                mono: mono0,
                size_bits: norm_bits(r0.style.size),
                bold: bold0,
                fill: r0.style.fill.clone(),
                anchor: "start",
                spacing_bits: norm_bits(0.0),
            },
            elem,
            rec,
        );
    }

    /// Render adjacent styled runs inside one `<text>` element with no inserted space between runs
    /// (used for `field_name?` with colored `?` and `↳ child_name` with colored `↳ `).
    pub fn rich_tight(
        &mut self,
        x: f64,
        y: f64,
        runs: &[StyledRun],
        bg: &str,
        lim: Option<(f64, f64)>,
    ) {
        if runs.is_empty() {
            return;
        }
        let r0 = &runs[0];
        let mono0 = r0.style.mono;
        let bold0 = r0.style.bold;
        let mut body = esc(&r0.text);
        let mut full = r0.text.clone();
        for run in &runs[1..] {
            let mono = run.style.mono;
            let bold = run.style.bold;
            let mut a = String::new();
            if (run.style.size - r0.style.size).abs() > 1e-6 {
                a.push_str(&format!(" font-size=\"{}\"", fmt_num(run.style.size)));
            }
            if mono != mono0 {
                a.push_str(&format!(
                    " font-family=\"{}\"",
                    if mono { MONO } else { SANS }
                ));
            }
            if bold != bold0 {
                a.push_str(&format!(
                    " font-weight=\"{}\"",
                    if bold { 700 } else { 400 }
                ));
            }
            body.push_str(&format!(
                "<tspan{a} class=\"{}\">{}</tspan>",
                cls_name('f', &run.style.fill),
                esc(&run.text)
            ));
            full.push_str(&run.text);
        }
        let mut total_w = 0.0;
        for run in runs {
            total_w += stw(&run.text, &run.style);
            self.used.insert(('f', run.style.fill.clone()));
            for (dark, name) in [(false, "light"), (true, "dark")] {
                let ratio = contrast(pal_color(&run.style.fill, dark), pal_color(bg, dark));
                if ratio < 4.5 {
                    self.problems.push(format!(
                        "contrast {ratio:.2} in {name} theme for {:?} ({} on {bg})",
                        run.text, run.style.fill
                    ));
                }
            }
        }
        let rec = TextRec {
            x,
            y: y - 0.78 * r0.style.size,
            w: total_w,
            h: r0.style.size,
            lim: lim.unwrap_or((PAD, self.width - PAD)),
            text: full,
        };
        let elem = format!(
            "<text x=\"{}\" y=\"{}\">{body}</text>",
            fmt_num(x),
            fmt_num(y)
        );
        self.push_group(
            GroupKey {
                mono: mono0,
                size_bits: norm_bits(r0.style.size),
                bold: bold0,
                fill: r0.style.fill.clone(),
                anchor: "start",
                spacing_bits: norm_bits(0.0),
            },
            elem,
            rec,
        );
    }

    pub fn finish(&mut self) -> String {
        let mut out = self.shapes.clone();
        self.texts.clear();
        if !self.strokes.is_empty() {
            let strokes_snapshot: Vec<(String, Vec<String>)> = self
                .strokes
                .iter()
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect();
            let mut arrows = Vec::with_capacity(strokes_snapshot.len());
            for (c, ds) in strokes_snapshot {
                let cls = self.cls(None, Some(&c));
                arrows.push(format!("<path d=\"{}\"{cls}/>", ds.concat()));
            }
            out.push(format!(
                "<g fill=\"none\" stroke-width=\"1.5\">\n{}\n</g>",
                arrows.join("\n")
            ));

            let heads_snapshot: Vec<(String, Vec<String>)> = self
                .heads
                .iter()
                .map(|(k, v)| (k.clone(), v.iter().cloned().collect()))
                .collect();
            for (c, ds) in heads_snapshot {
                let cls = self.cls(Some(&c), None);
                out.push(format!("<path d=\"{}\"{cls}/>", ds.concat()));
            }

            let mut seen_dots: Vec<(u64, u64, String)> = Vec::new();
            let dots_snapshot = self.dots.clone();
            for (x, y, c) in dots_snapshot {
                let key = (norm_bits(x), norm_bits(y), c.clone());
                if !seen_dots.contains(&key) {
                    seen_dots.push(key);
                    let cls = self.cls(Some(&c), None);
                    out.push(format!(
                        "<circle cx=\"{}\" cy=\"{}\" r=\"3\"{cls}/>",
                        fmt_num(x),
                        fmt_num(y)
                    ));
                }
            }
        }
        for mono in [false, true] {
            let mut inner = Vec::new();
            for (k, items) in &self.groups {
                if k.mono != mono {
                    continue;
                }
                let size = f64::from_bits(k.size_bits);
                let spacing = f64::from_bits(k.spacing_bits);
                let mut a = format!("font-size=\"{}\"", fmt_num(size));
                if k.bold {
                    a.push_str(" font-weight=\"700\"");
                }
                if k.anchor != "start" {
                    a.push_str(&format!(" text-anchor=\"{}\"", k.anchor));
                }
                if spacing != 0.0 {
                    a.push_str(&format!(" letter-spacing=\"{}\"", fmt_num(spacing)));
                }
                let elems: String = items.iter().map(|(t, _)| t.as_str()).collect();
                inner.push(format!(
                    "<g {a} class=\"{}\">{elems}</g>",
                    cls_name('f', &k.fill)
                ));
                for (_, rec) in items {
                    self.texts.push(rec.clone());
                }
            }
            if !inner.is_empty() {
                out.push(format!(
                    "<g font-family=\"{}\">\n{}\n</g>",
                    if mono { MONO } else { SANS },
                    inner.join("\n")
                ));
            }
        }
        out.join("\n")
    }

    pub fn style(&self) -> String {
        let rules = |dark: bool, only_changed: bool| -> String {
            let mut s = String::new();
            for (kind, token) in &self.used {
                let light_c = pal_color(token, false);
                let dark_c = pal_color(token, true);
                if only_changed && light_c == dark_c {
                    continue;
                }
                let prop = if *kind == 'f' { "fill" } else { "stroke" };
                let color = if dark { dark_c } else { light_c };
                s.push_str(&format!(".{}{{{prop}:{color}}}", cls_name(*kind, token)));
            }
            s
        };
        match self.theme {
            Theme::Auto => format!(
                "<style>{}@media (prefers-color-scheme:dark){{{}}}</style>",
                rules(false, false),
                rules(true, true)
            ),
            Theme::Light => format!("<style>{}</style>", rules(false, false)),
            Theme::Dark => format!("<style>{}</style>", rules(true, false)),
        }
    }

    pub fn record_problem(&mut self, msg: impl Into<String>) {
        self.problems.push(msg.into());
    }

    pub fn flow_crossings(&self) -> usize {
        crossings(&self.flows)
    }

    pub fn validate_geometry(&self, h: i64, expected: &[String], problems: &mut Vec<String>) {
        problems.extend(self.problems.iter().cloned());

        let hf = h as f64;
        for &(x, y, w, bh) in &self.rects {
            if x < 0.0 || y < 0.0 || x + w > self.width + 0.01 || y + bh > hf + 0.01 {
                problems.push(format!("rect outside canvas: ({x}, {y}, {w}, {bh})"));
            }
        }

        static FORBIDDEN: OnceLock<Vec<(Regex, &'static str)>> = OnceLock::new();
        let forbidden = FORBIDDEN.get_or_init(|| {
            vec![
                (
                    Regex::new(r"\+\s*\d+\s+more\b").unwrap(),
                    "a `+N more` string",
                ),
                (Regex::new(r"^CALLERS?$").unwrap(), "a CALLERS label"),
                (Regex::new(r"^CALLED BY$").unwrap(), "a CALLED BY label"),
                (Regex::new(r"^ERRORS$").unwrap(), "an ERRORS wall"),
                (Regex::new(r"\d+ internal\b").unwrap(), "an internal count"),
            ]
        });

        for t in &self.texts {
            let (lo, hi) = t.lim;
            if t.x < lo - 0.5 || t.x + t.w > hi + 0.5 {
                problems.push(format!(
                    "text outside its box ({:.1}..{:.1} not in {}..{}): {:?}",
                    t.x,
                    t.x + t.w,
                    fmt_num(lo),
                    fmt_num(hi),
                    t.text
                ));
            }
            if t.y < 0.0 || t.y + t.h > hf {
                problems.push(format!("text outside canvas: {:?}", t.text));
            }
            for (pat, what) in forbidden {
                if pat.is_match(&t.text) {
                    problems.push(format!("forbidden: {what} in {:?}", t.text));
                }
            }
        }

        fn hit(a: (f64, f64, f64, f64), b: (f64, f64, f64, f64)) -> bool {
            a.0 < b.0 + b.2 - 0.5
                && b.0 < a.0 + a.2 - 0.5
                && a.1 < b.1 + b.3 - 0.5
                && b.1 < a.1 + a.3 - 0.5
        }

        for i in 0..self.texts.len() {
            for j in (i + 1)..self.texts.len() {
                let a = &self.texts[i];
                let b = &self.texts[j];
                if hit((a.x, a.y, a.w, a.h), (b.x, b.y, b.w, b.h)) {
                    problems.push(format!("text overlap: {:?} / {:?}", a.text, b.text));
                }
            }
        }
        for i in 0..self.blocks.len() {
            for j in (i + 1)..self.blocks.len() {
                let a = &self.blocks[i];
                let b = &self.blocks[j];
                if hit((a.x, a.y, a.w, a.h), (b.x, b.y, b.w, b.h)) {
                    problems.push(format!("box overlap: {:?} / {:?}", a.label, b.label));
                }
            }
        }
        for (pts, label) in &self.arrows {
            for b in &self.blocks {
                if pts.iter().any(|&(px, py)| {
                    px > b.x + 2.0 && px < b.x + b.w - 2.0 && py > b.y + 2.0 && py < b.y + b.h - 2.0
                }) {
                    problems.push(format!("arrow {label:?} goes through box {:?}", b.label));
                }
            }
        }
        for pill in &self.pills {
            let p = &pill.parent;
            if pill.x < p.x - 0.5
                || pill.y < p.y - 0.5
                || pill.x + pill.w > p.x + p.w + 0.5
                || pill.y + pill.h > p.y + p.h + 0.5
            {
                problems.push(format!(
                    "pill {:?} leaves its box {:?}",
                    pill.label, p.label
                ));
            }
        }
        let k = crossings(&self.flows);
        if k > 0 {
            problems.push(format!("{k} arrow crossings"));
        }

        static WS_RE: OnceLock<Regex> = OnceLock::new();
        let ws = WS_RE.get_or_init(|| Regex::new(r"\s+").unwrap());
        let joined = self
            .texts
            .iter()
            .map(|t| t.text.as_str())
            .collect::<Vec<_>>()
            .join("\0");
        let packed = ws.replace_all(&joined, "").into_owned();
        let glued = packed.replace('\0', "");
        for s in expected {
            let key = ws.replace_all(s, "");
            if !packed.contains(key.as_ref()) && !glued.contains(key.as_ref()) {
                problems.push(format!("hidden or cut: {s:?}"));
            }
        }
    }
}
