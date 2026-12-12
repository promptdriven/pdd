// Prompt: prompts/cli/prompt-draw.prompt.md

//! V5.2 horizontal layout engine and SVG self-validator matching `render_prompt_svg_v52.py` §5.

use crate::canvas::{esc, BoxRec, Canvas, Theme, PAD, W, W_MAX};
use crate::metrics::{caps_w, flow_tokens, stw, tw, wrap, StyledRun, TextStyle};
use crate::model::{
    expected_strings, plural, CellKind, Entry, FlowGroup, PillItem, PromptModel, StructuredTable,
    SubtitleSource, TableField, TypePill,
};
use serde::Serialize;

const BAR: f64 = 36.0;
const BAR_LINE: f64 = 17.0;
const ROW: f64 = 34.0;
const LINE: f64 = 16.0;
const SUB_SIZE: f64 = 10.0;
const SUB_LINE: f64 = 14.0;
const SUB_MAX_WIDEN: f64 = 255.0;
const MW_MIN: f64 = 240.0;
const MW_MAX: f64 = 330.0;
const LANE: f64 = 56.0;
const STRUCTURED_LANE: f64 = 38.0;
const NODE: f64 = 26.0;
const NLINE: f64 = 15.0;
const NPAD: f64 = 11.0;
const NGAP: f64 = 8.0;
const STRUCTURED_NGAP: f64 = 20.0;
const NSIZE: f64 = 11.5;
const FLOW: f64 = 30.0;
const PILL: f64 = 26.0;
const PITCH: f64 = 32.0;
const BGAP: f64 = 16.0;
const REACH: f64 = 52.0;
const CALL: f64 = 18.0;
const CALL_GAP: f64 = 4.0;
const CALL_SIZE: f64 = 10.0;
const CALL_LINE: f64 = 12.0;

// Option B structured table visual geometry constants
const TBL_HDR_H: f64 = 27.0;
const TBL_OPT_BAND_H: f64 = 19.0;
const TBL_ROW_H: f64 = 22.0;
const TBL_SUB_H: f64 = 19.0;
const TBL_UNION_H: f64 = 20.0;
const TBL_BOT_PAD: f64 = 3.0;
const TBL_PAD_L: f64 = 11.0;
const TBL_PAD_R: f64 = 10.0;
const TBL_COL_GAP: f64 = 10.0;
const TBL_LINE_H: f64 = 13.5;
const TBL_PILL_LINE_H: f64 = 12.0;
const TBL_MIN_W: f64 = 168.0;
const TBL_MAX_IDEAL_W: f64 = 440.0;

fn name_code_style() -> TextStyle {
    TextStyle::new(12.0, true, true, "ink")
}
fn name_text_style() -> TextStyle {
    TextStyle::new(12.5, false, true, "ink")
}
fn sep_style() -> TextStyle {
    TextStyle::new(12.0, false, false, "faint")
}
fn tag_style() -> TextStyle {
    TextStyle::new(11.0, true, false, "muted")
}

fn caps(
    cv: &mut Canvas,
    x: f64,
    y: f64,
    s: &str,
    fill: &str,
    bg: &str,
    lim: Option<(f64, f64)>,
) -> f64 {
    cv.text(
        x,
        y,
        &s.to_uppercase(),
        10.5,
        fill,
        bg,
        false,
        true,
        "start",
        1.1,
        lim,
    )
}

fn entry_tokens(e: &Entry) -> Vec<(String, TextStyle)> {
    let st = if e.code {
        name_code_style()
    } else {
        name_text_style()
    };
    let mut toks = vec![(e.name.clone(), st)];
    if !e.tags.is_empty() {
        toks.push(("·".to_string(), sep_style()));
        let t_style = tag_style();
        for (i, t) in e.tags.iter().enumerate() {
            let suffix = if i + 1 < e.tags.len() { "," } else { "" };
            toks.push((format!("{t}{suffix}"), t_style.clone()));
        }
    }
    toks
}

fn pill_runs(it: &PillItem) -> Option<Vec<StyledRun>> {
    if it.contract.is_empty() {
        return None;
    }
    let fill = format!("{}_text", it.tone);
    let specs = [
        (
            it.name.as_str(),
            TextStyle::new(11.5, true, true, fill.clone()),
        ),
        ("·", TextStyle::new(11.5, true, false, fill.clone())),
        (
            it.contract.as_str(),
            TextStyle::new(11.5, true, false, fill),
        ),
    ];
    let mut runs: Vec<StyledRun> = Vec::with_capacity(3);
    let mut x = 0.0;
    for (s, st) in specs {
        if let Some(prev) = runs.last() {
            x += stw(&prev.text, &prev.style) + tw(" ", 11.5, true, false, 0.0);
        }
        runs.push(StyledRun {
            x,
            text: s.to_string(),
            style: st,
        });
    }
    Some(runs)
}

fn pill_need(it: &PillItem) -> f64 {
    let name_w = if let Some(runs) = pill_runs(it) {
        let last = runs.last().unwrap();
        last.x + stw(&last.text, &last.style)
    } else {
        tw(&it.name, 11.5, true, false, 0.0)
    };
    let tag_w = if !it.tag.is_empty() {
        tw(&it.tag, 10.5, false, false, 0.0) + 14.0
    } else {
        0.0
    };
    30.0 + name_w + tag_w + 10.0
}

fn call_w(label: &str) -> f64 {
    22.0 + tw(label, CALL_SIZE, true, false, 0.0) + 9.0
}

struct CallItem {
    x: f64,
    label: String,
    text: Vec<String>,
    w: f64,
    h: f64,
}

fn call_lines(labels: &[String], maxw: f64) -> Vec<Vec<CallItem>> {
    let mut lines: Vec<Vec<CallItem>> = Vec::new();
    let mut x = 0.0;
    for label in labels {
        let mut w = call_w(label);
        let mut text = vec![label.clone()];
        if w > maxw {
            text = wrap(label, (maxw - 31.0).max(12.0), CALL_SIZE, true, false);
            let max_tw = text
                .iter()
                .map(|t| tw(t, CALL_SIZE, true, false, 0.0))
                .fold(0.0f64, f64::max);
            w = 22.0 + max_tw + 9.0;
        }
        if lines.is_empty() || x + w > maxw {
            lines.push(Vec::new());
            x = 0.0;
        }
        let h = CALL + CALL_LINE * (text.len().saturating_sub(1) as f64);
        lines.last_mut().unwrap().push(CallItem {
            x,
            label: label.clone(),
            text,
            w,
            h,
        });
        x += w + 6.0;
    }
    lines
}

fn calls_height(lines: &[Vec<CallItem>]) -> f64 {
    lines
        .iter()
        .map(|ln| ln.iter().map(|it| it.h).fold(0.0f64, f64::max) + CALL_GAP)
        .sum()
}

fn draw_call(cv: &mut Canvas, px: f64, py: f64, item: &CallItem, parent: &BoxRec) {
    cv.pill(
        px,
        py,
        item.w,
        item.h,
        format!("(P) {}", item.label),
        parent.clone(),
    );
    cv.rect(
        px,
        py,
        item.w,
        item.h,
        CALL / 2.0,
        Some("P_fill"),
        Some("P_line"),
        None,
    );
    cv.circle(px + 10.0, py + CALL / 2.0, 6.0, "P_badge");
    cv.text(
        px + 10.0,
        py + 12.0,
        "P",
        8.0,
        "P_on",
        "P_badge",
        false,
        true,
        "middle",
        0.0,
        Some((px + 3.0, px + 17.0)),
    );
    for (k, t) in item.text.iter().enumerate() {
        cv.text(
            px + 21.0,
            py + 12.5 + CALL_LINE * (k as f64),
            t,
            CALL_SIZE,
            "P_text",
            "P_fill",
            true,
            false,
            "start",
            0.0,
            Some((px + 21.0, px + item.w - 4.0)),
        );
    }
}

fn draw_pill(
    cv: &mut Canvas,
    px: f64,
    py: f64,
    cw: f64,
    it: &PillItem,
    letter: &str,
    parent: Option<&BoxRec>,
) {
    let tone = &it.tone;
    if let Some(p) = parent {
        cv.pill(
            px,
            py,
            cw,
            PILL,
            format!("({letter}) {}", it.name),
            p.clone(),
        );
    }
    let fill = format!("{tone}_fill");
    let line = format!("{tone}_line");
    let badge = format!("{tone}_badge");
    let on = format!("{tone}_on");
    let text_c = format!("{tone}_text");
    cv.rect(px, py, cw, PILL, PILL / 2.0, Some(&fill), Some(&line), None);
    cv.circle(px + 14.0, py + PILL / 2.0, 8.0, &badge);
    cv.text(
        px + 14.0,
        py + 16.5,
        letter,
        9.5,
        &on,
        &badge,
        false,
        true,
        "middle",
        0.0,
        Some((px + 5.0, px + 23.0)),
    );
    let end = if let Some(runs) = pill_runs(it) {
        let last = runs.last().unwrap();
        let e = last.x + stw(&last.text, &last.style);
        cv.rich(
            px + 28.0,
            py + 17.0,
            &runs,
            &fill,
            Some((px + 28.0, px + cw - 6.0)),
        );
        e
    } else {
        cv.text(
            px + 28.0,
            py + 17.0,
            &it.name,
            11.5,
            &text_c,
            &fill,
            true,
            false,
            "start",
            0.0,
            Some((px + 28.0, px + cw - 6.0)),
        )
    };
    if !it.tag.is_empty() {
        cv.text(
            px + cw - 12.0,
            py + 17.0,
            &it.tag,
            10.5,
            &text_c,
            &fill,
            false,
            false,
            "end",
            0.0,
            Some((px + 28.0 + end + 4.0, px + cw - 4.0)),
        );
    }
}

struct FlatFieldRow {
    name: String,
    optional: bool,
    depth: usize,
    type_pill: Option<TypePill>,
}

struct PlannedTableRow {
    depth: usize,
    optional: bool,
    name_lines: Vec<String>,
    pill: Option<PlannedTypePill>,
    row_h: f64,
}

struct PlannedTypePill {
    tone: String,
    lines: Vec<String>,
    w: f64,
    h: f64,
    font_size: f64,
}

struct PlannedHeader {
    source_lines: Vec<String>,
    source_pill_w: f64,
    source_pill_h: f64,
    stacked: bool,
    summary_text: String,
    hdr_h: f64,
}

struct PlannedTable {
    w: f64,
    h: f64,
    header: PlannedHeader,
    req_rows: Vec<PlannedTableRow>,
    opt_top_count: usize,
    opt_rows: Vec<PlannedTableRow>,
    union_lines: Vec<String>,
    union_h: f64,
}

fn flatten_table_groups(
    tbl: &StructuredTable,
) -> (Vec<FlatFieldRow>, Vec<FlatFieldRow>, usize, usize) {
    fn push_descendants(children: &[TableField], depth: usize, out: &mut Vec<FlatFieldRow>) {
        for c in children {
            out.push(FlatFieldRow {
                name: c.name.clone(),
                optional: c.optional,
                depth,
                type_pill: c.type_pill.clone(),
            });
            push_descendants(&c.children, depth + 1, out);
        }
    }

    let mut req = Vec::new();
    let mut opt = Vec::new();
    let mut req_top = 0usize;
    let mut opt_top = 0usize;
    for f in &tbl.fields {
        let row = FlatFieldRow {
            name: f.name.clone(),
            optional: f.optional,
            depth: 0,
            type_pill: f.type_pill.clone(),
        };
        if f.optional {
            opt_top += 1;
            opt.push(row);
            push_descendants(&f.children, 1, &mut opt);
        } else {
            req_top += 1;
            req.push(row);
            push_descendants(&f.children, 1, &mut req);
        }
    }
    (req, opt, req_top, opt_top)
}

fn table_summary_label(req_top: usize, opt_top: usize) -> String {
    if req_top > 0 && opt_top > 0 {
        format!("{req_top} req · {opt_top} opt")
    } else if req_top > 0 {
        format!("{req_top} req")
    } else {
        format!("{opt_top} opt")
    }
}

fn row_indent_x(depth: usize) -> f64 {
    if depth == 0 {
        TBL_PAD_L
    } else {
        19.0 + 10.0 * ((depth - 1) as f64)
    }
}

fn row_name_metrics(depth: usize, optional: bool) -> (f64, bool) {
    if depth > 0 {
        (10.0, false)
    } else if optional {
        (10.3, false)
    } else {
        (10.5, true)
    }
}

fn single_line_field_w(r: &FlatFieldRow) -> f64 {
    let (fs, bold) = row_name_metrics(r.depth, r.optional);
    let prefix_w = if r.depth > 0 {
        tw("↳ ", fs, true, false, 0.0)
    } else {
        0.0
    };
    let name_w = tw(&r.name, fs, true, bold, 0.0);
    let q_w = if r.optional {
        tw("?", fs, true, true, 0.0)
    } else {
        0.0
    };
    prefix_w + name_w + q_w
}

fn single_line_pill_w(pill: &TypePill, depth: usize) -> f64 {
    let fs = if depth > 0 { 9.2 } else { 9.6 };
    (tw(&pill.label, fs, true, true, 0.0) + 13.0).ceil()
}

fn ideal_table_width(tbl: &StructuredTable) -> f64 {
    let (req, opt, req_top, opt_top) = flatten_table_groups(tbl);
    let summary = table_summary_label(req_top, opt_top);
    let count_w = tw(&summary, 9.2, false, true, 0.0);

    let mut need = if let Some(src) = &tbl.source {
        let pill_w = (tw(src, 9.5, true, true, 0.0) + 15.0).ceil();
        9.0 + pill_w + 12.0 + count_w + 10.0
    } else {
        TBL_PAD_L + count_w + TBL_PAD_R
    };

    for r in req.iter().chain(opt.iter()) {
        let indent = row_indent_x(r.depth);
        let nw = single_line_field_w(r);
        let pw = r
            .type_pill
            .as_ref()
            .map(|p| single_line_pill_w(p, r.depth))
            .unwrap_or(0.0);
        let row_need = indent + nw + if pw > 0.0 { TBL_COL_GAP + pw } else { 0.0 } + TBL_PAD_R;
        need = need.max(row_need);
    }

    if opt_top > 0 {
        let band = format!("OPTIONAL ({opt_top})");
        need = need.max(TBL_PAD_L + tw(&band, 8.6, false, true, 0.9) + TBL_PAD_R);
    }
    if let Some(suf) = &tbl.union_suffix {
        need = need.max(TBL_PAD_L + tw(suf, 9.6, true, true, 0.0) + TBL_PAD_R);
    }

    let rounded = 2.0 * (need / 2.0).ceil();
    rounded.clamp(TBL_MIN_W, TBL_MAX_IDEAL_W)
}

fn plan_table_row(r: &FlatFieldRow, box_w: f64) -> PlannedTableRow {
    let indent = row_indent_x(r.depth);
    let (fs, bold) = row_name_metrics(r.depth, r.optional);
    let base_row_h = if r.depth > 0 { TBL_SUB_H } else { TBL_ROW_H };
    let inner_w = (box_w - indent - TBL_PAD_R).max(60.0);

    let pill = r.type_pill.as_ref().map(|p| {
        let pfs = if r.depth > 0 { 9.2 } else { 9.6 };
        let base_ph = if r.depth > 0 { 14.5 } else { 16.0 };
        let natural_pw = single_line_pill_w(p, r.depth);
        let natural_nw = single_line_field_w(r);
        // Allow pill to stay single-line whenever it fits alongside the name OR uses <= 48% of row
        let max_pill_w = if natural_nw + TBL_COL_GAP + natural_pw <= inner_w {
            natural_pw
        } else {
            (inner_w * 0.48)
                .max(54.0)
                .min((inner_w - 58.0 - TBL_COL_GAP).max(48.0))
        };
        if natural_pw <= max_pill_w {
            PlannedTypePill {
                tone: p.tone.clone(),
                lines: vec![p.label.clone()],
                w: natural_pw,
                h: base_ph,
                font_size: pfs,
            }
        } else {
            let wrap_w = (max_pill_w - 13.0).max(28.0);
            let lines = wrap(&p.label, wrap_w, pfs, true, true);
            let max_lw = lines
                .iter()
                .map(|ln| tw(ln, pfs, true, true, 0.0))
                .fold(0.0f64, f64::max);
            let w = (max_lw + 13.0).ceil();
            let h = if lines.len() == 1 {
                base_ph
            } else {
                5.0 + TBL_PILL_LINE_H * (lines.len() as f64)
            };
            PlannedTypePill {
                tone: p.tone.clone(),
                lines,
                w,
                h,
                font_size: pfs,
            }
        }
    });

    let pill_reserved = pill.as_ref().map(|p| p.w + TBL_COL_GAP).unwrap_or(0.0);
    let prefix_w = if r.depth > 0 {
        tw("↳ ", fs, true, false, 0.0)
    } else {
        0.0
    };
    let q_w = if r.optional {
        tw("?", fs, true, true, 0.0)
    } else {
        0.0
    };
    let name_avail = (inner_w - pill_reserved - prefix_w).max(32.0);
    let name_lines = if tw(&r.name, fs, true, bold, 0.0) + q_w <= name_avail {
        vec![r.name.clone()]
    } else {
        // Reserve space for trailing `?` on the last line
        let mut wrapped = wrap(&r.name, (name_avail - q_w).max(24.0), fs, true, bold);
        if wrapped.is_empty() {
            wrapped.push(r.name.clone());
        }
        wrapped
    };

    let text_h = base_row_h + TBL_LINE_H * (name_lines.len().saturating_sub(1) as f64);
    let pill_need_h = pill.as_ref().map(|p| p.h + 6.0).unwrap_or(0.0);
    let row_h = text_h.max(pill_need_h);

    PlannedTableRow {
        depth: r.depth,
        optional: r.optional,
        name_lines,
        pill,
        row_h,
    }
}

fn plan_table(tbl: &StructuredTable, maxw: f64) -> PlannedTable {
    let (req, opt, req_top, opt_top) = flatten_table_groups(tbl);
    let summary_text = table_summary_label(req_top, opt_top);
    let ideal_w = ideal_table_width(tbl);
    let w = ideal_w.min(maxw).max(TBL_MIN_W.min(maxw));

    // Plan header bar (source pill + right-aligned count badge)
    let count_w = tw(&summary_text, 9.2, false, true, 0.0);
    let header = if let Some(src) = &tbl.source {
        let natural_pw = (tw(src, 9.5, true, true, 0.0) + 15.0).ceil();
        if 9.0 + natural_pw + 12.0 + count_w + 10.0 <= w {
            PlannedHeader {
                source_lines: vec![src.clone()],
                source_pill_w: natural_pw,
                source_pill_h: 18.0,
                stacked: false,
                summary_text,
                hdr_h: TBL_HDR_H,
            }
        } else {
            let wrap_w = (w - 9.0 - 10.0 - 15.0).max(40.0);
            let lines = wrap(src, wrap_w, 9.5, true, true);
            let max_lw = lines
                .iter()
                .map(|ln| tw(ln, 9.5, true, true, 0.0))
                .fold(0.0f64, f64::max);
            let pw = (max_lw + 15.0).ceil().min(w - 18.0);
            let ph = 6.0 + 12.0 * (lines.len() as f64);
            let hdr_h = 5.0 + ph + 16.0;
            PlannedHeader {
                source_lines: lines,
                source_pill_w: pw,
                source_pill_h: ph,
                stacked: true,
                summary_text,
                hdr_h,
            }
        }
    } else {
        PlannedHeader {
            source_lines: Vec::new(),
            source_pill_w: 0.0,
            source_pill_h: 0.0,
            stacked: false,
            summary_text,
            hdr_h: 24.0,
        }
    };

    let req_rows: Vec<PlannedTableRow> = req.iter().map(|r| plan_table_row(r, w)).collect();
    let opt_rows: Vec<PlannedTableRow> = opt.iter().map(|r| plan_table_row(r, w)).collect();

    let (union_lines, union_h) = if let Some(suf) = &tbl.union_suffix {
        let lines = wrap(suf, (w - TBL_PAD_L - TBL_PAD_R).max(40.0), 9.6, true, true);
        let uh = TBL_UNION_H + TBL_LINE_H * (lines.len().saturating_sub(1) as f64);
        (lines, uh)
    } else {
        (Vec::new(), 0.0)
    };

    let mut h = header.hdr_h;
    for r in &req_rows {
        h += r.row_h;
    }
    if !opt_rows.is_empty() {
        h += TBL_OPT_BAND_H;
        for r in &opt_rows {
            h += r.row_h;
        }
    }
    if union_h > 0.0 {
        h += union_h;
    } else {
        h += TBL_BOT_PAD;
    }

    PlannedTable {
        w,
        h,
        header,
        req_rows,
        opt_top_count: opt_top,
        opt_rows,
        union_lines,
        union_h,
    }
}

fn ideal_node_width(g: &FlowGroup) -> f64 {
    match &g.kind {
        CellKind::Table(tbl) => ideal_table_width(tbl),
        CellKind::Contract => {
            let dummy = PillItem {
                name: g.text.clone(),
                tag: String::new(),
                tone: "C".to_string(),
                contract: String::new(),
                keys: Vec::new(),
            };
            pill_need(&dummy).min(TBL_MAX_IDEAL_W)
        }
        CellKind::Text => (tw(&g.text, NSIZE, true, false, 0.0) + 2.0 * NPAD).min(300.0),
        CellKind::None => 0.0,
    }
}

fn fit_node(g: &mut FlowGroup, maxw: f64) {
    if let CellKind::Table(tbl) = &g.kind {
        let plan = plan_table(tbl, maxw);
        g.lines.clear();
        g.w = plan.w;
        g.h = plan.h;
        return;
    }
    if g.kind == CellKind::Contract {
        let dummy = PillItem {
            name: g.text.clone(),
            tag: String::new(),
            tone: "C".to_string(),
            contract: String::new(),
            keys: Vec::new(),
        };
        let need = pill_need(&dummy);
        if need <= maxw {
            g.lines = vec![g.text.clone()];
            g.w = need;
        } else {
            g.lines = wrap(&g.text, (maxw - 40.0).max(20.0), 11.5, true, false);
            g.w = g
                .lines
                .iter()
                .map(|t| tw(t, 11.5, true, false, 0.0))
                .fold(0.0f64, f64::max)
                + 40.0;
        }
        g.h = NODE + NLINE * (g.lines.len().saturating_sub(1) as f64);
        return;
    }
    let mut w = maxw - 2.0 * NPAD;
    let lines = wrap(&g.text, w, NSIZE, true, false);
    let max_word = g
        .text
        .split_whitespace()
        .map(|word| tw(word, NSIZE, true, false, 0.0))
        .fold(0.0f64, f64::max);
    let floor = w.min(max_word);
    while w - 6.0 >= floor && wrap(&g.text, w - 6.0, NSIZE, true, false).len() == lines.len() {
        w -= 6.0;
    }
    g.lines = wrap(&g.text, w, NSIZE, true, false);
    g.w = g
        .lines
        .iter()
        .map(|s| tw(s, NSIZE, true, false, 0.0))
        .fold(0.0f64, f64::max)
        + 2.0 * NPAD;
    g.h = NODE + NLINE * (g.lines.len().saturating_sub(1) as f64);
}

#[allow(clippy::too_many_arguments)]
fn draw_table_type_pill(
    cv: &mut Canvas,
    right_edge_x: f64,
    row_y: f64,
    row_h: f64,
    pill: &PlannedTypePill,
    parent: &BoxRec,
) -> f64 {
    let px = right_edge_x - pill.w;
    let py = row_y + (row_h - pill.h) / 2.0;
    let fill = format!("{}_fill", pill.tone);
    let line = format!("{}_line", pill.tone);
    let text_c = format!("{}_text", pill.tone);
    cv.pill(px, py, pill.w, pill.h, pill.lines.join(" "), parent.clone());
    cv.rect(px, py, pill.w, pill.h, 4.0, Some(&fill), Some(&line), None);
    if pill.lines.len() == 1 {
        let offset = if pill.font_size < 9.4 { 4.0 } else { 4.3 };
        let ty = py + pill.h - offset;
        cv.text(
            px + pill.w / 2.0,
            ty,
            &pill.lines[0],
            pill.font_size,
            &text_c,
            &fill,
            true,
            true,
            "middle",
            0.0,
            Some((px + 1.0, px + pill.w - 1.0)),
        );
    } else {
        for (k, ln) in pill.lines.iter().enumerate() {
            let ty = py + 11.5 + TBL_PILL_LINE_H * (k as f64);
            cv.text(
                px + pill.w / 2.0,
                ty,
                ln,
                pill.font_size,
                &text_c,
                &fill,
                true,
                true,
                "middle",
                0.0,
                Some((px + 1.0, px + pill.w - 1.0)),
            );
        }
    }
    px
}

#[allow(clippy::too_many_arguments)]
fn draw_table_row_content(
    cv: &mut Canvas,
    x: f64,
    w: f64,
    ry: f64,
    fill_h: f64,
    row: &PlannedTableRow,
    row_bg: &str,
    is_bottom_band: bool,
    parent: &BoxRec,
) {
    if is_bottom_band {
        cv.bottom_round(x, ry, w, fill_h, 7.0, row_bg);
    } else {
        cv.rect(x, ry, w, fill_h, 0.0, Some(row_bg), None, None);
    }

    // Subtle left tree accent for nested children (depth >= 1)
    if row.depth > 0 {
        let bar_x = x + 12.0 + 10.0 * ((row.depth - 1) as f64);
        cv.rect(bar_x, ry, 2.0, fill_h, 0.0, Some("line2"), None, None);
    }

    let pill_left_x = if let Some(pill) = &row.pill {
        draw_table_type_pill(cv, x + w - TBL_PAD_R, ry, row.row_h, pill, parent)
    } else {
        x + w - TBL_PAD_R + TBL_COL_GAP
    };

    let indent_x = x + row_indent_x(row.depth);
    let (fs, bold) = row_name_metrics(row.depth, row.optional);
    let text_lim = Some((indent_x - 0.5, pill_left_x - TBL_COL_GAP + 2.0));
    let first_baseline = ry + if row.depth > 0 { 13.0 } else { 15.0 };
    let name_fill = if row.depth > 0 {
        "body"
    } else if row.optional {
        "muted"
    } else {
        "ink"
    };
    let last_idx = row.name_lines.len().saturating_sub(1);
    let cont_x = if row.depth > 0 {
        indent_x + tw("↳ ", fs, true, false, 0.0)
    } else {
        indent_x
    };

    for (k, ln) in row.name_lines.iter().enumerate() {
        let by = first_baseline + TBL_LINE_H * (k as f64);
        let is_first = k == 0;
        let is_last = k == last_idx;
        let mut runs: Vec<StyledRun> = Vec::new();
        let line_x = if is_first { indent_x } else { cont_x };
        if is_first && row.depth > 0 {
            runs.push(StyledRun {
                x: 0.0,
                text: "↳ ".to_string(),
                style: TextStyle::new(fs, true, false, "indigo_t"),
            });
        }
        runs.push(StyledRun {
            x: 0.0,
            text: ln.clone(),
            style: TextStyle::new(fs, true, bold, name_fill),
        });
        if is_last && row.optional {
            runs.push(StyledRun {
                x: 0.0,
                text: "?".to_string(),
                style: TextStyle::new(fs, true, true, "indigo_t"),
            });
        }
        if runs.len() == 1 {
            let r0 = &runs[0];
            cv.text(
                line_x,
                by,
                &r0.text,
                r0.style.size,
                &r0.style.fill,
                row_bg,
                r0.style.mono,
                r0.style.bold,
                "start",
                0.0,
                text_lim,
            );
        } else {
            cv.rich_tight(line_x, by, &runs, row_bg, text_lim);
        }
    }
}

fn draw_table_node(
    cv: &mut Canvas,
    x: f64,
    w: f64,
    g: &FlowGroup,
    tbl: &StructuredTable,
    is_input: bool,
    label: &str,
) {
    let y = g.y;
    let h = g.h;
    let plan = plan_table(tbl, g.w);
    let box_rec = BoxRec::new(x, y, w, h, format!("{label} table"));

    let base_fill = if is_input { "tbl_in_a" } else { "surface" };
    let alt_fill = if is_input { "tbl_in_b" } else { "tbl_out_b" };
    let hdr_fill = if is_input {
        "tbl_in_hdr"
    } else {
        "tbl_out_hdr"
    };
    let sub_fill = if is_input {
        "tbl_in_sub"
    } else {
        "tbl_out_sub"
    };

    // Base rounded background fill
    cv.rect(x, y, w, h, 7.0, Some(base_fill), None, None);

    // Header band (rounded top corners, pure GitHub-safe path — zero clipPath)
    let hdr_h = plan.header.hdr_h;
    cv.top_round(x, y, w, hdr_h, 7.0, hdr_fill);
    cv.line(x, y + hdr_h, x + w, y + hdr_h, "line2");

    // Header left `from <record>` teal pill (when present)
    if !plan.header.source_lines.is_empty() {
        let pill_x = x + 9.0;
        let pill_y = if plan.header.stacked {
            y + 5.0
        } else {
            y + (hdr_h - plan.header.source_pill_h) / 2.0
        };
        let pw = plan.header.source_pill_w;
        let ph = plan.header.source_pill_h;
        cv.pill(
            pill_x,
            pill_y,
            pw,
            ph,
            plan.header.source_lines.join(" "),
            box_rec.clone(),
        );
        cv.rect(
            pill_x,
            pill_y,
            pw,
            ph,
            (ph / 2.0).min(9.0),
            Some("C_fill"),
            Some("C_line"),
            None,
        );
        for (k, ln) in plan.header.source_lines.iter().enumerate() {
            let ty = if plan.header.source_lines.len() == 1 {
                pill_y + 12.3
            } else {
                pill_y + 11.5 + 12.0 * (k as f64)
            };
            cv.text(
                pill_x + pw / 2.0,
                ty,
                ln,
                9.5,
                "C_text",
                "C_fill",
                true,
                true,
                "middle",
                0.0,
                Some((pill_x + 1.0, pill_x + pw - 1.0)),
            );
        }
    }

    // Header right-aligned count badge (`N req · M opt`, `N req`, or `M opt`)
    let summary_y = if plan.header.stacked {
        y + hdr_h - 4.5
    } else if hdr_h < 26.0 {
        y + 15.5
    } else {
        y + 17.0
    };
    let summary_min_x = if !plan.header.source_lines.is_empty() && !plan.header.stacked {
        x + 9.0 + plan.header.source_pill_w + 8.0
    } else {
        x + 8.0
    };
    cv.text(
        x + w - 10.0,
        summary_y,
        &plan.header.summary_text,
        9.2,
        "muted",
        hdr_fill,
        false,
        true,
        "end",
        0.0,
        Some((summary_min_x, x + w - 4.0)),
    );

    let mut ry = y + hdr_h;
    let has_opt = !plan.opt_rows.is_empty();
    let has_union = plan.union_h > 0.0;

    // Required rows (bold ink)
    let mut stripe = 0usize;
    for (idx, row) in plan.req_rows.iter().enumerate() {
        let is_child = row.depth > 0;
        let is_last_card_row = !has_opt && !has_union && idx + 1 == plan.req_rows.len();
        let fill_h = if is_last_card_row {
            row.row_h + TBL_BOT_PAD
        } else {
            row.row_h
        };
        let row_bg = if is_child {
            sub_fill
        } else if stripe % 2 == 1 {
            alt_fill
        } else {
            base_fill
        };
        if !is_child {
            stripe += 1;
        }
        draw_table_row_content(
            cv,
            x,
            w,
            ry,
            fill_h,
            row,
            row_bg,
            is_last_card_row,
            &box_rec,
        );
        ry += row.row_h;
    }

    // Optional section divider band + muted optional rows
    if has_opt {
        cv.rect(x, ry, w, TBL_OPT_BAND_H, 0.0, Some(hdr_fill), None, None);
        cv.line(x, ry, x + w, ry, "line2");
        cv.line(x, ry + TBL_OPT_BAND_H, x + w, ry + TBL_OPT_BAND_H, "line");
        let band_label = format!("OPTIONAL ({})", plan.opt_top_count);
        cv.text(
            x + TBL_PAD_L,
            ry + 12.8,
            &band_label,
            8.6,
            "muted",
            hdr_fill,
            false,
            true,
            "start",
            0.9,
            Some((x + 4.0, x + w - 4.0)),
        );
        ry += TBL_OPT_BAND_H;

        let mut opt_stripe = 0usize;
        for (idx, row) in plan.opt_rows.iter().enumerate() {
            let is_child = row.depth > 0;
            let is_last_card_row = !has_union && idx + 1 == plan.opt_rows.len();
            let fill_h = if is_last_card_row {
                row.row_h + TBL_BOT_PAD
            } else {
                row.row_h
            };
            let row_bg = if is_child {
                sub_fill
            } else if opt_stripe % 2 == 1 {
                alt_fill
            } else {
                base_fill
            };
            if !is_child {
                opt_stripe += 1;
            }
            draw_table_row_content(
                cv,
                x,
                w,
                ry,
                fill_h,
                row,
                row_bg,
                is_last_card_row,
                &box_rec,
            );
            ry += row.row_h;
        }
    }

    // Optional trailing union suffix bottom band (e.g. `| null`)
    if has_union {
        cv.bottom_round(x, ry, w, plan.union_h, 7.0, hdr_fill);
        cv.line(x, ry, x + w, ry, "line2");
        for (k, ln) in plan.union_lines.iter().enumerate() {
            cv.text(
                x + TBL_PAD_L,
                ry + 13.5 + TBL_LINE_H * (k as f64),
                ln,
                9.6,
                "muted",
                hdr_fill,
                true,
                true,
                "start",
                0.0,
                Some((x + 4.0, x + w - 4.0)),
            );
        }
    }

    // Outer crisp rounded border on top
    cv.rect(x, y, w, h, 7.0, None, Some("line2"), None);
}

fn draw_node(cv: &mut Canvas, x: f64, w: f64, g: &FlowGroup, fill: &str, label: &str) {
    let y = g.y;
    let h = g.h;
    let cw = cv.width() - 2.0 * PAD;
    let full_label = format!("{label} {}", g.text);
    cv.block(x, y, w, h, full_label.clone());
    cv.pill(
        x,
        y,
        w,
        h,
        full_label,
        BoxRec::new(PAD, 0.0, cw, 1e9, "card"),
    );
    if let CellKind::Table(tbl) = &g.kind {
        draw_table_node(cv, x, w, g, tbl, label == "INPUT", label);
        return;
    }
    if g.kind == CellKind::Contract && g.lines.len() == 1 {
        let pill = PillItem {
            name: g.text.clone(),
            tag: String::new(),
            tone: "C".to_string(),
            contract: String::new(),
            keys: Vec::new(),
        };
        draw_pill(cv, x, y, w, &pill, "C", None);
        return;
    }
    if g.kind == CellKind::Contract {
        cv.rect(x, y, w, h, PILL / 2.0, Some("C_fill"), Some("C_line"), None);
        cv.circle(x + 14.0, y + PILL / 2.0, 8.0, "C_badge");
        cv.text(
            x + 14.0,
            y + 16.5,
            "C",
            9.5,
            "C_on",
            "C_badge",
            false,
            true,
            "middle",
            0.0,
            Some((x + 5.0, x + 23.0)),
        );
        for (k, s) in g.lines.iter().enumerate() {
            cv.text(
                x + 28.0,
                y + 17.0 + NLINE * (k as f64),
                s,
                11.5,
                "C_text",
                "C_fill",
                true,
                false,
                "start",
                0.0,
                Some((x + 28.0, x + w - 6.0)),
            );
        }
        return;
    }
    cv.rect(x, y, w, h, 6.0, Some(fill), Some("line2"), None);
    let base = y + h / 2.0 - NLINE * (g.lines.len().saturating_sub(1) as f64) / 2.0 + 4.0;
    for (k, s) in g.lines.iter().enumerate() {
        cv.text(
            x + NPAD,
            base + NLINE * (k as f64),
            s,
            NSIZE,
            "body",
            fill,
            true,
            false,
            "start",
            0.0,
            Some((x + 4.0, x + w - 4.0)),
        );
    }
}

fn stack(groups: &mut [FlowGroup], top: f64, bottom: f64, ngap: f64) -> f64 {
    if groups.is_empty() {
        return 0.0;
    }
    let mut cur = top;
    for g in groups.iter_mut() {
        g.y = (g.want - g.h / 2.0).max(cur);
        cur = g.y + g.h + ngap;
    }
    let mut limit = bottom;
    for g in groups.iter_mut().rev() {
        g.y = g.y.min(limit - g.h);
        limit = g.y - ngap;
    }
    (top - groups[0].y).max(0.0)
}

fn has_structured_tables(m: &PromptModel) -> bool {
    m.in_groups
        .iter()
        .chain(m.out_groups.iter())
        .any(|g| matches!(g.kind, CellKind::Table(_)))
}

struct TopMetrics {
    canvas_w: f64,
    mw: f64,
    mx: f64,
    in_maxw: f64,
    out_maxw: f64,
    lane: f64,
    ngap: f64,
    bar: f64,
    id_lines: Vec<String>,
    stats: String,
    smono: bool,
    idw: f64,
    has_structured: bool,
}

fn compute_top_metrics(m: &PromptModel, narrow: bool) -> TopMetrics {
    let has_structured = has_structured_tables(m);
    let lane = if has_structured {
        STRUCTURED_LANE
    } else {
        LANE
    };
    let ngap = if has_structured {
        STRUCTURED_NGAP
    } else {
        NGAP
    };

    let toks: Vec<Vec<(String, TextStyle)>> = m.entries.iter().map(entry_tokens).collect();
    let mut widest = 0.0f64;
    for t in &toks {
        for r in flow_tokens(t, 1e9) {
            if let Some(last) = r.last() {
                widest = widest.max(last.x + stw(&last.text, &last.style));
            }
        }
    }
    for e in &m.entries {
        for lab in &e.call_labels {
            widest = widest.max(call_w(lab).min(MW_MAX - 50.0));
        }
        if has_structured {
            if let Some(sub) = &e.subtitle {
                match sub {
                    SubtitleSource::Table(s) => {
                        widest = widest.max(tw(s, SUB_SIZE, false, false, 0.0).min(SUB_MAX_WIDEN));
                    }
                    SubtitleSource::Heading(s) => {
                        let sw = tw(s, SUB_SIZE, false, false, 0.0);
                        if sw <= SUB_MAX_WIDEN {
                            widest = widest.max(sw);
                        }
                    }
                }
            }
        }
    }

    let idw = tw(&m.id, 13.5, true, true, 0.0);
    let (stats, smono) =
        if !m.signature.is_empty() && tw(&m.signature, 11.0, true, false, 0.0) <= MW_MAX - 32.0 {
            (m.signature.clone(), true)
        } else {
            (
                format!(
                    "{} {}",
                    m.entries.len(),
                    plural(&m.entry_word, m.entries.len())
                ),
                false,
            )
        };
    let sw = tw(&stats, if smono { 11.0 } else { 11.5 }, smono, false, 0.0);
    let one_line = 16.0 + idw + 18.0 + sw + 16.0;
    let mw_cap = if has_structured { 310.0 } else { MW_MAX };
    let base_mw = (widest + 52.0)
        .max(if narrow { MW_MIN } else { one_line })
        .max(MW_MIN);
    let mw = (2.0 * (base_mw / 2.0).ceil()).min(mw_cap);
    let id_lines = if one_line <= mw {
        vec![m.id.clone()]
    } else {
        wrap(&m.id, mw - 32.0, 13.5, true, true)
    };
    let bar = if one_line <= mw {
        BAR
    } else {
        BAR + BAR_LINE * (id_lines.len() as f64) - 1.0
    };

    if !has_structured {
        let mx = (W - mw) / 2.0;
        let side = mx - lane - PAD;
        return TopMetrics {
            canvas_w: W,
            mw,
            mx,
            in_maxw: side,
            out_maxw: side,
            lane,
            ngap,
            bar,
            id_lines,
            stats,
            smono,
            idw,
            has_structured,
        };
    }

    let has_in = !m.in_groups.is_empty();
    let has_out = !m.out_groups.is_empty();
    let in_ideal = if has_in {
        m.in_groups
            .iter()
            .map(ideal_node_width)
            .fold(caps_w("Inputs"), f64::max)
    } else {
        0.0
    };
    let out_ideal = if has_out {
        m.out_groups
            .iter()
            .map(ideal_node_width)
            .fold(caps_w("Outputs"), f64::max)
    } else {
        0.0
    };

    let needed_w = 2.0 * PAD
        + in_ideal
        + if has_in { lane } else { 0.0 }
        + mw
        + if has_out { lane } else { 0.0 }
        + out_ideal;
    let canvas_w = (2.0 * (needed_w / 2.0).ceil()).clamp(W, W_MAX);
    let avail = canvas_w
        - 2.0 * PAD
        - mw
        - if has_in { lane } else { 0.0 }
        - if has_out { lane } else { 0.0 };

    let (in_maxw, out_maxw) = match (has_in, has_out) {
        (true, true) => {
            if in_ideal + out_ideal <= avail {
                (in_ideal, out_ideal)
            } else {
                let min_side = (avail / 2.0).min(200.0);
                let raw_in =
                    (avail * in_ideal / (in_ideal + out_ideal)).clamp(min_side, avail - min_side);
                let in_alloc = 2.0 * (raw_in / 2.0).floor();
                (in_alloc, avail - in_alloc)
            }
        }
        (true, false) => (avail.min(TBL_MAX_IDEAL_W), 0.0),
        (false, true) => (0.0, avail.min(TBL_MAX_IDEAL_W)),
        (false, false) => (0.0, 0.0),
    };

    TopMetrics {
        canvas_w,
        mw,
        mx: (canvas_w - mw) / 2.0, // refined after fit_node in draw_top
        in_maxw,
        out_maxw,
        lane,
        ngap,
        bar,
        id_lines,
        stats,
        smono,
        idw,
        has_structured,
    }
}

fn draw_top(cv: &mut Canvas, y: f64, m: &mut PromptModel, narrow: bool) -> (f64, f64, f64) {
    let tm = compute_top_metrics(m, narrow);
    let toks: Vec<Vec<(String, TextStyle)>> = m.entries.iter().map(entry_tokens).collect();
    let mw = tm.mw;
    let bar = tm.bar;
    let lane = tm.lane;
    let ngap = tm.ngap;
    let canvas_w = cv.width();
    let x1 = canvas_w - PAD;

    for g in m.in_groups.iter_mut() {
        fit_node(g, tm.in_maxw);
    }
    for g in m.out_groups.iter_mut() {
        fit_node(g, tm.out_maxw);
    }

    let in_w = m
        .in_groups
        .iter()
        .map(|g| g.w)
        .fold(caps_w("Inputs"), f64::max);
    let out_w = m
        .out_groups
        .iter()
        .map(|g| g.w)
        .fold(caps_w("Outputs"), f64::max);

    let (in_x, mx, out_x) = if tm.has_structured {
        match (!m.in_groups.is_empty(), !m.out_groups.is_empty()) {
            (true, true) => {
                let block_w = in_w + lane + mw + lane + out_w;
                let ix = ((canvas_w - block_w) / 2.0).max(PAD);
                let mx_pos = ix + in_w + lane;
                let ox = mx_pos + mw + lane;
                (ix, mx_pos, ox)
            }
            (true, false) => {
                let block_w = in_w + lane + mw;
                let ix = ((canvas_w - block_w) / 2.0).max(PAD);
                let mx_pos = ix + in_w + lane;
                (ix, mx_pos, mx_pos + mw + lane)
            }
            (false, true) => {
                let block_w = mw + lane + out_w;
                let mx_pos = ((canvas_w - block_w) / 2.0).max(PAD);
                (PAD, mx_pos, mx_pos + mw + lane)
            }
            (false, false) => (PAD, (canvas_w - mw) / 2.0, (canvas_w + mw) / 2.0 + lane),
        }
    } else {
        let mx_pos = tm.mx;
        (mx_pos - lane - in_w, mx_pos, mx_pos + mw + lane)
    };

    let name_x = mx + 36.0;
    let name_w = mw - 50.0;

    let names: Vec<Vec<Vec<StyledRun>>> = toks.iter().map(|t| flow_tokens(t, name_w)).collect();
    let subtitles: Vec<Vec<String>> = m
        .entries
        .iter()
        .map(|e| match &e.subtitle {
            Some(SubtitleSource::Table(s)) => wrap(s, name_w, SUB_SIZE, false, false),
            Some(SubtitleSource::Heading(s)) => {
                if tw(s, SUB_SIZE, false, false, 0.0) <= name_w {
                    vec![s.clone()]
                } else {
                    Vec::new()
                }
            }
            None => Vec::new(),
        })
        .collect();
    let sub_heights: Vec<f64> = subtitles
        .iter()
        .map(|sl| {
            if sl.is_empty() {
                0.0
            } else {
                SUB_LINE * (sl.len() as f64) + 3.0
            }
        })
        .collect();
    let pills: Vec<Vec<Vec<CallItem>>> = m
        .entries
        .iter()
        .map(|e| call_lines(&e.call_labels, name_w))
        .collect();
    let extra: Vec<f64> = pills
        .iter()
        .zip(sub_heights.iter())
        .map(|(pl, &sh)| sh + calls_height(pl))
        .collect();
    let mut rh: Vec<f64> = names
        .iter()
        .zip(extra.iter())
        .map(|(nl, &ex)| ROW + LINE * (nl.len().saturating_sub(1) as f64) + ex)
        .collect();

    for g in m.in_groups.iter().chain(m.out_groups.iter()) {
        let sum_rh: f64 = g.rows.iter().map(|&r| rh[r]).sum();
        let lack = (g.h + ngap - sum_rh).max(0.0);
        if lack > 0.0 && !g.rows.is_empty() {
            let add = lack / (g.rows.len() as f64);
            for &r in &g.rows {
                rh[r] += add;
            }
        }
    }

    let ry = y + bar;
    let mut tops = vec![0.0; m.entries.len()];
    let mut mid = vec![0.0; m.entries.len()];
    let mut bottom = ry;
    let mut fitted = false;
    for _ in 0..60 {
        let mut acc = ry;
        for i in 0..m.entries.len() {
            tops[i] = acc;
            mid[i] = acc + rh[i] / 2.0;
            acc += rh[i];
        }
        bottom = acc;
        for g in m.in_groups.iter_mut() {
            g.want = g.rows.iter().map(|&r| mid[r]).sum::<f64>() / (g.rows.len() as f64);
        }
        for g in m.out_groups.iter_mut() {
            g.want = g.rows.iter().map(|&r| mid[r]).sum::<f64>() / (g.rows.len() as f64);
        }
        let l1 = stack(&mut m.in_groups, ry + ngap / 2.0, bottom - ngap / 2.0, ngap);
        let l2 = stack(
            &mut m.out_groups,
            ry + ngap / 2.0,
            bottom - ngap / 2.0,
            ngap,
        );
        let lack = l1.max(l2);
        if lack < 0.01 {
            fitted = true;
            break;
        }
        let add = lack / (rh.len() as f64) + 0.5;
        for h in &mut rh {
            *h += add;
        }
    }
    if !fitted {
        cv.record_problem("the input and output nodes do not fit beside the rows");
    }
    let mh = bottom - y;

    let box_rec = BoxRec::new(mx, y, mw, mh, "MODULE");
    cv.block(mx, y, mw, mh, "MODULE");
    cv.rect(
        mx + 1.0,
        y + 3.0,
        mw - 2.0,
        mh,
        10.0,
        Some("bar"),
        None,
        Some(0.07),
    );
    cv.rect(mx, y, mw, mh, 10.0, Some("surface"), Some("line2"), None);
    cv.top_round(mx, y, mw, bar, 10.0, "bar");
    if (bar - BAR).abs() < 1e-9 {
        cv.text(
            mx + 16.0,
            y + 23.0,
            &m.id,
            13.5,
            "bar_ink",
            "bar",
            true,
            true,
            "start",
            0.0,
            Some((mx, mx + mw)),
        );
        cv.text(
            mx + mw - 16.0,
            y + 23.0,
            &tm.stats,
            if tm.smono { 11.0 } else { 11.5 },
            "bar_muted",
            "bar",
            tm.smono,
            false,
            "end",
            0.0,
            Some((mx + 16.0 + tm.idw + 6.0, mx + mw)),
        );
    } else {
        for (k, t) in tm.id_lines.iter().enumerate() {
            cv.text(
                mx + 16.0,
                y + 22.0 + BAR_LINE * (k as f64),
                t,
                13.5,
                "bar_ink",
                "bar",
                true,
                true,
                "start",
                0.0,
                Some((mx + 8.0, mx + mw - 8.0)),
            );
        }
        cv.text(
            mx + 16.0,
            y + 21.0 + BAR_LINE * (tm.id_lines.len() as f64),
            &tm.stats,
            if tm.smono { 11.0 } else { 11.5 },
            "bar_muted",
            "bar",
            tm.smono,
            false,
            "start",
            0.0,
            Some((mx + 8.0, mx + mw - 8.0)),
        );
    }

    for (i, nl) in names.iter().enumerate() {
        if i > 0 {
            cv.line(mx, tops[i], mx + mw, tops[i], "line");
        }
        let base = mid[i] - (LINE * (nl.len().saturating_sub(1) as f64) + extra[i]) / 2.0
            + if extra[i] > 0.0 { 2.5 } else { 4.5 };
        let after_name = base + LINE * (nl.len().saturating_sub(1) as f64);
        if !subtitles[i].is_empty() {
            let sub_y0 = after_name + 15.5;
            for (k, sl) in subtitles[i].iter().enumerate() {
                cv.text(
                    name_x,
                    sub_y0 + SUB_LINE * (k as f64),
                    sl,
                    SUB_SIZE,
                    "muted",
                    "surface",
                    false,
                    false,
                    "start",
                    0.0,
                    Some((name_x, mx + mw - 6.0)),
                );
            }
        }
        let mut py = after_name + sub_heights[i] + 8.0;
        for pl in &pills[i] {
            for item in pl {
                draw_call(cv, name_x + item.x, py, item, &box_rec);
            }
            let row_h = pl.iter().map(|it| it.h).fold(0.0f64, f64::max);
            py += row_h + CALL_GAP;
        }
        cv.text(
            mx + 14.0,
            base,
            &(i + 1).to_string(),
            11.0,
            "faint",
            "surface",
            false,
            true,
            "start",
            0.0,
            Some((mx, name_x)),
        );
        for (k, runs) in nl.iter().enumerate() {
            if runs.len() > 1 {
                cv.rich(
                    name_x,
                    base + LINE * (k as f64),
                    runs,
                    "surface",
                    Some((name_x, mx + mw)),
                );
            } else if let Some(r0) = runs.first() {
                cv.text(
                    name_x,
                    base + LINE * (k as f64),
                    &r0.text,
                    r0.style.size,
                    &r0.style.fill,
                    "surface",
                    r0.style.mono,
                    r0.style.bold,
                    "start",
                    0.0,
                    Some((name_x, mx + mw)),
                );
            }
        }
    }

    if !m.in_groups.is_empty() {
        caps(
            cv,
            in_x,
            y + 23.0,
            "Inputs",
            "indigo_t",
            "canvas",
            Some((in_x, mx)),
        );
    }
    if !m.out_groups.is_empty() {
        caps(
            cv,
            out_x,
            y + 23.0,
            "Outputs",
            "slate_t",
            "canvas",
            Some((out_x, x1)),
        );
    }
    for g in &m.in_groups {
        draw_node(cv, in_x, in_w, g, "slate_bg", "INPUT");
        let color = if g.kind == CellKind::Contract {
            "C_arrow"
        } else {
            "slate"
        };
        for &r in &g.rows {
            cv.flow(
                in_x + in_w,
                g.y + g.h / 2.0,
                mx - 1.0,
                mid[r],
                color,
                true,
                true,
                format!("input -> {}", m.entries[r].name),
            );
        }
    }
    for g in &m.out_groups {
        draw_node(cv, out_x, out_w, g, "surface", "OUTPUT");
        let color = if g.kind == CellKind::Contract {
            "C_arrow"
        } else {
            "slate"
        };
        for &r in &g.rows {
            cv.flow(
                mx + mw,
                mid[r],
                out_x - 1.0,
                g.y + g.h / 2.0,
                color,
                true,
                true,
                format!("{} -> output", m.entries[r].name),
            );
        }
    }
    (mx, mw, y + mh)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BoxMode {
    Left,
    Top,
}

#[derive(Clone)]
struct PlannedSec {
    tone: String,
    label: String,
    items: Vec<PillItem>,
    cols: usize,
    cw: f64,
    sh: f64,
}

#[derive(Clone)]
struct BoxPlan {
    secs: Vec<PlannedSec>,
    h: f64,
    lbl: f64,
    mode: BoxMode,
    w: f64,
    need: f64,
}

fn grid(items: &[PillItem], width: f64, max_cols: usize) -> (usize, usize, f64) {
    let need = items.iter().map(pill_need).fold(0.0f64, f64::max);
    let upper = max_cols.min(items.len()).max(1);
    for cols in (1..=upper).rev() {
        let cw = (width - 8.0 * ((cols - 1) as f64)) / (cols as f64);
        if cols == 1 || need <= cw {
            let rows = items.len().div_ceil(cols);
            return (cols, rows, cw);
        }
    }
    (1, items.len(), width)
}

fn plan_box(
    sections: &[(String, String, Vec<PillItem>)],
    width: f64,
    mode: BoxMode,
    max_cols: usize,
) -> BoxPlan {
    let lbl = if mode == BoxMode::Left {
        sections
            .iter()
            .map(|(_, lab, _)| caps_w(lab))
            .fold(0.0f64, f64::max)
            + 18.0
    } else {
        0.0
    };
    let inner = width - 32.0 - lbl;
    let mut raw_secs = Vec::with_capacity(sections.len());
    for (tone, label, items) in sections {
        let (cols, rows, cw) = grid(items, inner, max_cols);
        let sh = (if mode == BoxMode::Left { 24.0 } else { 40.0 }) + (rows as f64) * PITCH - 6.0;
        raw_secs.push((
            tone.clone(),
            label.clone(),
            items.clone(),
            cols,
            rows,
            cw,
            sh,
        ));
    }

    let mut full: Vec<f64> = Vec::new();
    for (_, _, items, _, rows, cw, _) in &raw_secs {
        let max_need = items.iter().map(pill_need).fold(0.0f64, f64::max);
        if (*rows > 1 || (items.len() as f64) * (max_need + 16.0) >= 0.8 * inner)
            && !full.iter().any(|&v| (v - *cw).abs() < 1e-12)
        {
            full.push(*cw);
        }
    }
    full.sort_by(|a, b| a.total_cmp(b));

    let mut out = Vec::with_capacity(raw_secs.len());
    let mut natural = 0.0f64;
    for (tone, label, items, cols, rows, mut cw, sh) in raw_secs {
        let need = items.iter().map(pill_need).fold(0.0f64, f64::max);
        let in_full = full.iter().any(|&v| (v - cw).abs() < 1e-12);
        if rows == 1 && !in_full {
            let fit = full.iter().copied().find(|&c| {
                need <= c && (cols as f64) * c + 8.0 * ((cols - 1) as f64) <= inner + 0.01
            });
            cw = fit.unwrap_or(need + 16.0);
        }
        natural =
            natural.max(32.0 + lbl + (cols as f64) * (need + 4.0) + 8.0 * ((cols - 1) as f64));
        out.push(PlannedSec {
            tone,
            label,
            items,
            cols,
            cw,
            sh,
        });
    }
    let h = out.iter().map(|s| s.sh).sum();
    BoxPlan {
        secs: out,
        h,
        lbl,
        mode,
        w: width,
        need: natural,
    }
}

fn draw_box(cv: &mut Canvas, x: f64, y: f64, p: &BoxPlan, h: f64, name: &str) {
    let w = p.w;
    let add = (h - p.h) / (p.secs.len() as f64);
    let box_rec = BoxRec::new(x, y, w, h, name);
    cv.block(x, y, w, h, name);
    cv.rect(x, y, w, h, 10.0, Some("surface"), Some("line2"), None);
    let mut sy = y;
    for (i, sec) in p.secs.iter().enumerate() {
        if i > 0 {
            cv.line(x, sy, x + w, sy, "line");
        }
        let top = sy + add / 2.0;
        let fill = format!("{}_text", sec.tone);
        let (px0, py0) = if p.mode == BoxMode::Left {
            caps(
                cv,
                x + 16.0,
                top + 29.0,
                &sec.label,
                &fill,
                "surface",
                Some((x, x + 16.0 + p.lbl)),
            );
            (x + 16.0 + p.lbl, top + 12.0)
        } else {
            caps(
                cv,
                x + 16.0,
                top + 19.0,
                &sec.label,
                &fill,
                "surface",
                Some((x, x + w)),
            );
            (x + 16.0, top + 28.0)
        };
        for (k, it) in sec.items.iter().enumerate() {
            let px = px0 + ((k % sec.cols) as f64) * (sec.cw + 8.0);
            let py = py0 + ((k / sec.cols) as f64) * PITCH;
            draw_pill(cv, px, py, sec.cw, it, &sec.tone, Some(&box_rec));
        }
        sy += sec.sh + add;
    }
}

fn draw_deps(cv: &mut Canvas, y: f64, m: &PromptModel, mx: f64, mw: f64) -> (f64, bool) {
    let left: Vec<(String, String, Vec<PillItem>)> = m.groups.clone();
    let right: Vec<(String, String, Vec<PillItem>)> = m
        .port_groups
        .iter()
        .map(|(lab, items)| ("E".to_string(), lab.clone(), items.clone()))
        .collect();
    if left.is_empty() && right.is_empty() {
        return (y, false);
    }
    let canvas_w = cv.width();
    let x0 = PAD;
    let x1 = canvas_w - PAD;
    let cw = x1 - x0;
    let mod_mid = mx + mw / 2.0;
    let top = y + FLOW;
    let binds = !right.is_empty() && right.iter().all(|(_, lab, _)| lab == "PORT BINDINGS");

    if !left.is_empty() && !right.is_empty() {
        type SplitScore = (bool, i64, i64, bool, i64, bool, bool, usize);
        let mut best: Option<(SplitScore, BoxPlan, BoxPlan)> = None;
        let rmin = (x1 - (mx + mw - REACH + BGAP / 2.0)).max(120.0);
        let rmax = (x1 - (mx + REACH + BGAP / 2.0)).max(rmin);
        for rmode in [BoxMode::Top, BoxMode::Left] {
            for pcols in [1usize, 2, 3] {
                let need = plan_box(&right, rmax, rmode, pcols).need;
                let rw = need.max(rmin).min(rmax);
                let pr = plan_box(&right, rw, rmode, pcols);
                for lmode in [BoxMode::Left, BoxMode::Top] {
                    let pl = plan_box(&left, cw - BGAP - rw, lmode, 4);
                    let score = (
                        pl.need > pl.w + 0.01 || pr.need > pr.w + 0.01,
                        pl.h.max(pr.h).round_ties_even() as i64,
                        (pl.h - pr.h).abs().round_ties_even() as i64,
                        need > rmax,
                        (rw - need).abs().round_ties_even() as i64,
                        lmode == BoxMode::Top,
                        rmode == BoxMode::Left,
                        pcols,
                    );
                    if best.as_ref().is_none_or(|b| score < b.0) {
                        best = Some((score, pl, pr.clone()));
                    }
                }
            }
        }
        let (_, pl, pr) = best.unwrap();
        let (mut hl, mut hr) = (pl.h, pr.h);

        let mut combined = left.clone();
        combined.extend(right.clone());
        let f_left = plan_box(&combined, cw, BoxMode::Left, 4);
        let f_top = plan_box(&combined, cw, BoxMode::Top, 4);
        let full = {
            let k_left = (f_left.need > cw, f_left.h);
            let k_top = (f_top.need > cw, f_top.h);
            if (!k_top.0 && k_left.0) || (k_top.0 == k_left.0 && k_top.1 < k_left.1) {
                f_top
            } else {
                f_left
            }
        };
        let tight = pl.need > pl.w + 0.01 || pr.need > pr.w + 0.01;
        if tight || hl.max(hr) - full.h > 64.0 {
            draw_box(cv, x0, top, &full, full.h, "DEPENDENCIES");
            cv.down(
                mod_mid,
                y,
                top - 1.0,
                "slate",
                true,
                "module -> dependencies",
            );
            return (top + full.h, true);
        }
        if (hl - hr).abs() <= 64.0 {
            let h = hl.max(hr);
            hl = h;
            hr = h;
        }
        let lx = x0;
        let rx = x1 - pr.w;
        draw_box(cv, lx, top, &pl, hl, "INTERNAL");
        draw_box(cv, rx, top, &pr, hr, "PORTS");
        cv.down(
            (mx + (mx + mw).min(lx + pl.w)) / 2.0,
            y,
            top - 1.0,
            "slate",
            true,
            "module -> internal",
        );
        cv.down(
            (mx.max(rx) + mx + mw) / 2.0,
            y,
            top - 1.0,
            "E_arrow",
            !binds,
            "module -> ports",
        );
        return (top + hl.max(hr), false);
    }

    let is_left = !left.is_empty();
    let secs = if is_left { &left } else { &right };
    let mut best: Option<((i64, i64, bool), BoxPlan)> = None;
    for width in [mw.max(400.0), 560.0, 720.0, cw] {
        let width = width.min(cw);
        for mode in [BoxMode::Left, BoxMode::Top] {
            let p = plan_box(secs, width, mode, 4);
            let score = (
                p.h.round_ties_even() as i64,
                width.round_ties_even() as i64,
                mode == BoxMode::Top,
            );
            if p.need <= width && best.as_ref().is_none_or(|b| score < b.0) {
                best = Some((score, p));
            }
        }
    }
    let p = match best {
        Some((_, p)) => p,
        None => plan_box(secs, cw, BoxMode::Top, 4),
    };
    let bx = (mod_mid - p.w / 2.0).clamp(x0, x1 - p.w);
    draw_box(
        cv,
        bx,
        top,
        &p,
        p.h,
        if is_left { "INTERNAL" } else { "PORTS" },
    );
    cv.down(
        mod_mid,
        y,
        top - 1.0,
        if is_left { "slate" } else { "E_arrow" },
        !binds,
        "module -> dependencies",
    );
    (top + p.h, false)
}

fn layout(m: &mut PromptModel, theme: Theme) -> (Canvas, i64, i64, bool) {
    let mut m_narrow = m.clone();
    let mut m_wide = m.clone();
    let narrow_w = compute_top_metrics(&m_narrow, true).canvas_w;
    let wide_w = compute_top_metrics(&m_wide, false).canvas_w;
    let narrow_bottom = draw_top(
        &mut Canvas::with_width(theme, narrow_w),
        PAD,
        &mut m_narrow,
        true,
    )
    .2;
    let wide_bottom = draw_top(
        &mut Canvas::with_width(theme, wide_w),
        PAD,
        &mut m_wide,
        false,
    )
    .2;
    let narrow = narrow_bottom < wide_bottom - 12.0;

    let canvas_w = if narrow { narrow_w } else { wide_w };
    let mut cv = Canvas::with_width(theme, canvas_w);
    let (mx, mw, bottom) = draw_top(&mut cv, PAD, m, narrow);
    let (bottom, stacked) = draw_deps(&mut cv, bottom, m, mx, mw);
    let h = (bottom + PAD).round_ties_even() as i64;
    (cv, canvas_w.round_ties_even() as i64, h, stacked)
}

const ALLOWED_TAGS: &[&str] = &[
    "svg", "defs", "style", "g", "rect", "line", "path", "circle", "polygon", "text", "tspan",
    "title", "desc",
];

fn validate(svg: &str, cv: &Canvas, w: i64, h: i64, m: &PromptModel) -> Vec<String> {
    let mut problems = Vec::new();
    let expected = expected_strings(m);
    cv.validate_geometry(h, &expected, &mut problems);
    problems.extend(m.notes.iter().cloned());

    match roxmltree::Document::parse(svg) {
        Ok(doc) => {
            let root = doc.root_element();
            for node in doc.descendants().filter(|n| n.is_element()) {
                let tag = node.tag_name().name();
                if !ALLOWED_TAGS.contains(&tag) {
                    problems.push(format!("tag <{tag}> is not GitHub-safe"));
                }
                for attr in node.attributes() {
                    if matches!(attr.name(), "href" | "onload" | "onclick") {
                        problems.push(format!("attribute {} is not GitHub-safe", attr.name()));
                    }
                }
            }
            let want_vb = format!("0 0 {w} {h}");
            if root.attribute("viewBox") != Some(want_vb.as_str()) {
                problems.push("viewBox does not match width/height".to_string());
            }
        }
        Err(err) => {
            problems.push(format!("invalid XML: {err}"));
        }
    }

    for c in &m.contracts {
        if c.keys.first().is_some_and(|k| m.drawn_keys.contains(k)) {
            problems.push(format!("contract {:?} is drawn twice", c.name));
        }
    }
    for it in &m.prompts {
        if m.inline.contains(&it.name) {
            problems.push(format!("prompt {:?} is on a row and in PROMPTS", it.name));
        }
    }
    problems
}

#[derive(Debug, Clone, Serialize)]
pub struct RenderOutput {
    pub id: String,
    pub svg: String,
    pub width: i64,
    pub height: i64,
    pub bytes: usize,
    pub problems: Vec<String>,
    pub entries: usize,
    pub word: String,
    pub inputs: usize,
    pub outputs: usize,
    pub merged: usize,
    pub inline: usize,
    pub crossings: usize,
    pub stacked: bool,
    pub deps: [usize; 4],
}

pub fn render_model(m: &mut PromptModel, theme: Theme) -> RenderOutput {
    let (mut cv, w, h, stacked) = layout(m, theme);
    let bg_cls = cv.cls(Some("canvas"), Some("line"));
    let bg = format!(
        "<rect x=\"0.5\" y=\"0.5\" width=\"{}\" height=\"{}\" rx=\"12\"{bg_cls}/>",
        w - 1,
        h - 1
    );
    let body = cv.finish();
    let svg = format!(
        "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{w}\" height=\"{h}\" viewBox=\"0 0 {w} {h}\" role=\"img\"><title>{title}</title>{style}\n{bg}\n{body}\n</svg>\n",
        title = esc(&format!("Inputs, outputs and dependencies of {}", m.id)),
        style = cv.style(),
    );
    let problems = validate(&svg, &cv, w, h, m);
    let merged = m
        .in_groups
        .iter()
        .chain(m.out_groups.iter())
        .filter(|g| g.rows.len() > 1)
        .count();
    let cross = cv.flow_crossings();
    let bytes = svg.len();
    RenderOutput {
        id: m.id.clone(),
        svg,
        width: w,
        height: h,
        bytes,
        problems,
        entries: m.entries.len(),
        word: plural(&m.entry_word, m.entries.len()),
        inputs: m.in_groups.len(),
        outputs: m.out_groups.len(),
        merged,
        inline: m.inline.len(),
        crossings: cross,
        stacked,
        deps: [
            m.prompts.len(),
            m.contracts.len(),
            m.state.len(),
            m.ports.len(),
        ],
    }
}
