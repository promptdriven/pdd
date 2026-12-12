// Prompt: prompts/cli/prompt-draw.prompt.md

//! Option B structured I/O tables: grouped field/type table planning and drawing for typed object cells.

use crate::canvas::{BoxRec, Canvas};
use crate::metrics::{tw, wrap, StyledRun, TextStyle};
use crate::model::{shows_optional_mark, FlowGroup, StructuredTable, TableField, TypePill};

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
pub(crate) const TBL_MAX_IDEAL_W: f64 = 440.0;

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

pub(crate) struct PlannedTable {
    pub(crate) w: f64,
    pub(crate) h: f64,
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
    let q_w = if shows_optional_mark(r.depth, r.optional) {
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

pub(crate) fn ideal_table_width(tbl: &StructuredTable) -> f64 {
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
    let q_w = if shows_optional_mark(r.depth, r.optional) {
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

pub(crate) fn plan_table(tbl: &StructuredTable, maxw: f64) -> PlannedTable {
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
        if is_last && shows_optional_mark(row.depth, row.optional) {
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

pub(crate) fn draw_table_node(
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
