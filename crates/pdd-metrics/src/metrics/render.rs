//! Terminal table and standalone HTML dashboard renderers for Autopilot metrics
//! (`formatMetricsText` and `renderMetricsHtml` from `src/metrics-model.mjs`).

use serde_json::Value;

fn render_table(headers: &[&str], right_align: &[bool], rows: &[Vec<String>]) -> String {
    let mut widths: Vec<usize> = headers.iter().map(|h| h.len()).collect();
    for r in rows {
        for (i, cell) in r.iter().enumerate() {
            if i < widths.len() {
                widths[i] = widths[i].max(cell.len());
            }
        }
    }
    let fmt_row = |cells: &[String]| -> String {
        let mut line = String::new();
        for (i, cell) in cells.iter().enumerate() {
            if i > 0 {
                line.push_str("   ");
            }
            let w = widths.get(i).copied().unwrap_or(0);
            if right_align.get(i).copied().unwrap_or(false) {
                line.push_str(&format!("{cell:>w$}"));
            } else {
                line.push_str(&format!("{cell:<w$}"));
            }
        }
        line.trim_end().to_string()
    };
    let h_cells: Vec<String> = headers.iter().map(|s| (*s).to_string()).collect();
    let mut out = vec![fmt_row(&h_cells)];
    for r in rows {
        out.push(fmt_row(r));
    }
    out.join("\n")
}

fn render_overview_section(report: &Value) -> String {
    let headers = [
        "Window",
        "Pool",
        "Taken",
        "PRs",
        "Merged (Conv%)",
        "Regressions",
    ];
    let align = [false, true, true, true, true, true];
    let row_of = |w: &Value| {
        vec![
            w.get("label")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string(),
            w.get("poolDisplay")
                .and_then(Value::as_str)
                .unwrap_or("?")
                .to_string(),
            w.get("taken")
                .and_then(Value::as_u64)
                .unwrap_or(0)
                .to_string(),
            w.get("prCreated")
                .and_then(Value::as_u64)
                .unwrap_or(0)
                .to_string(),
            w.get("mergedDisplay")
                .and_then(Value::as_str)
                .unwrap_or("0 (n/a)")
                .to_string(),
            w.get("regressionsDisplay")
                .and_then(Value::as_str)
                .unwrap_or("0 (n/a)")
                .to_string(),
        ]
    };
    if report.get("byRepo").and_then(Value::as_bool) == Some(true) {
        let mut blocks = Vec::new();
        if let Some(wins) = report["overview"]["perRepoWindows"].as_array() {
            for win in wins {
                let mut rows = Vec::new();
                if let Some(rs) = win["rows"].as_array() {
                    for r in rs {
                        rows.push(row_of(r));
                    }
                }
                rows.push(row_of(&win["total"]));
                let tbl = render_table(
                    &[
                        "Repo",
                        "Pool",
                        "Taken",
                        "PRs",
                        "Merged (Conv%)",
                        "Regressions",
                    ],
                    &align,
                    &rows,
                );
                blocks.push(format!(
                    "{}\n{tbl}",
                    win.get("label").and_then(Value::as_str).unwrap_or("")
                ));
            }
        }
        return blocks.join("\n\n");
    }
    let mut rows = Vec::new();
    if let Some(wins) = report["overview"]["windows"].as_array() {
        for w in wins {
            rows.push(row_of(w));
        }
    }
    if let Some(t) = report["overview"].get("target").filter(|v| v.is_object()) {
        rows.push(vec![
            t.get("label")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string(),
            "-".to_string(),
            "-".to_string(),
            "-".to_string(),
            t.get("convDisplay")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string(),
            t.get("regressionDisplay")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string(),
        ]);
    }
    render_table(&headers, &align, &rows)
}

fn render_stages_section(report: &Value) -> String {
    let s = &report["stages"];
    let mut lines = vec![format!(
        "Funnel & Gates · {} · {} Taken -> {} PRs -> {} Merged",
        s["window"]["label"].as_str().unwrap_or(""),
        s["taken"].as_u64().unwrap_or(0),
        s["pr"].as_u64().unwrap_or(0),
        s["merged"].as_u64().unwrap_or(0),
    )];
    if let Some(fl) = s["funnel"]["line"].as_str() {
        lines.push(format!("- Funnel: {fl}"));
    }
    if let Some(sfl) = s["stageFunnelLine"].as_str() {
        lines.push(format!("- {sfl}"));
    }
    for key in [
        "beforePr",
        "unmergedPrs",
        "prGates",
        "promptChecks",
        "regressions",
    ] {
        if let Some(sum) = s[key]["summary"].as_str() {
            lines.push(format!("- {sum}"));
        }
    }
    if let Some(cs) = report["cohort"]["summary"].as_str() {
        lines.push(format!("- {cs}"));
    }
    lines.join("\n")
}

fn render_skills_section(report: &Value) -> String {
    let sk = &report["skills"];
    let mut rows = Vec::new();
    let push_row = |r: &Value, out: &mut Vec<Vec<String>>| {
        out.push(vec![
            r["skill"].as_str().unwrap_or("").to_string(),
            r["taken"].as_u64().unwrap_or(0).to_string(),
            r["prCreated"].as_u64().unwrap_or(0).to_string(),
            r["mergedDisplay"].as_str().unwrap_or("0 (n/a)").to_string(),
            r["medianDisplay"].as_str().unwrap_or("n/a").to_string(),
        ]);
    };
    if let Some(arr) = sk["rows"].as_array() {
        for r in arr {
            push_row(r, &mut rows);
        }
    }
    push_row(&sk["total"], &mut rows);
    let tbl = render_table(
        &["Skill", "Taken", "PRs", "Merged (Conv%)", "Median Time"],
        &[false, true, true, true, true],
        &rows,
    );
    format!(
        "Work Mix · {}\n{tbl}",
        sk["window"]["label"].as_str().unwrap_or("")
    )
}

/// Format a metrics report as human-readable terminal tables.
pub fn format_metrics_text(report: &Value, view_override: Option<&str>) -> String {
    let view = view_override
        .or_else(|| report.get("view").and_then(Value::as_str))
        .unwrap_or("overview");
    let scope = report["scopeLabel"].as_str().unwrap_or("0 repos");
    let date_label = report
        .get("date")
        .and_then(Value::as_str)
        .or_else(|| report.get("displayDate").and_then(Value::as_str))
        .unwrap_or("");
    let open_label = report["openNowDisplay"].as_str().unwrap_or("?");
    let mut lines = vec![format!(
        "PDD Autopilot Metrics · {scope} · {date_label} · Open now: {open_label}"
    )];
    if report["recording"]["enabled"].as_bool() == Some(false) {
        lines.push(
            "Recording: OFF (existing history shown; run \"pdd metrics on\" to resume)".to_string(),
        );
    }
    lines.push(String::new());

    match view {
        "stages" => lines.push(render_stages_section(report)),
        "skills" => lines.push(render_skills_section(report)),
        "full" => {
            lines.push(render_overview_section(report));
            lines.push(String::new());
            lines.push(render_stages_section(report));
            lines.push(String::new());
            lines.push(render_skills_section(report));
        }
        _ => {
            lines.push(render_overview_section(report));
            lines.push(String::new());
            lines.push(render_stages_section(report));
        }
    }

    if let Some(inv) = report.get("investigation").filter(|v| v.is_object()) {
        if let Some(sum) = inv.get("summary").filter(|v| v.is_object()) {
            lines.push(String::new());
            lines.push(format!(
                "Daily Investigation ({}) · Unique: {} · New: {} · Deduplicated: {}",
                inv.get("date").and_then(Value::as_str).unwrap_or("latest"),
                sum.get("uniqueFindings")
                    .and_then(Value::as_u64)
                    .unwrap_or(0),
                sum.get("newFindings").and_then(Value::as_u64).unwrap_or(0),
                sum.get("deduplicatedCount")
                    .and_then(Value::as_u64)
                    .unwrap_or(0),
            ));
        }
    }
    lines.join("\n")
}

fn escape_html(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&#39;")
}

/// Render a standalone self-contained HTML dashboard for `pdd metrics --html`.
pub fn render_metrics_html(report: &Value) -> String {
    let scope = report["scopeLabel"].as_str().unwrap_or("0 repos");
    let date_label = report
        .get("date")
        .and_then(Value::as_str)
        .or_else(|| report.get("displayDate").and_then(Value::as_str))
        .unwrap_or("");
    let open_label = report["openNowDisplay"].as_str().unwrap_or("?");
    let tz = report["timezone"].as_str().unwrap_or("UTC");
    let enabled = report["recording"]["enabled"].as_bool() != Some(false);
    let text_body = format_metrics_text(report, Some("full"));

    format!(
        r#"<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>PDD Autopilot Metrics · {scope_esc}</title>
  <style>
    body {{ margin: 0; font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif; background: #0f172a; color: #f8fafc; padding: 32px 20px; }}
    .wrap {{ max-width: 1080px; margin: 0 auto; }}
    header {{ display: flex; justify-content: space-between; align-items: baseline; border-bottom: 1px solid #334155; padding-bottom: 16px; margin-bottom: 24px; }}
    .meta {{ color: #94a3b8; font-size: 0.9rem; }}
    .pill {{ padding: 2px 10px; border-radius: 999px; font-size: 0.85rem; font-weight: 600; background: {pill_bg}; color: {pill_fg}; }}
    pre {{ background: #1e293b; border: 1px solid #334155; border-radius: 12px; padding: 20px; overflow-x: auto; line-height: 1.5; }}
  </style>
</head>
<body>
  <div class="wrap">
    <header>
      <div>
        <h1>PDD Autopilot Metrics</h1>
        <div class="meta">{scope_esc} · {date_esc} · Open now: {open_esc} · Timezone: {tz_esc}</div>
      </div>
      <div><span class="pill">Recording: {rec_lbl}</span></div>
    </header>
    <pre>{body_esc}</pre>
  </div>
</body>
</html>
"#,
        scope_esc = escape_html(scope),
        date_esc = escape_html(date_label),
        open_esc = escape_html(open_label),
        tz_esc = escape_html(tz),
        pill_bg = if enabled {
            "rgba(52, 211, 153, 0.15)"
        } else {
            "rgba(251, 191, 36, 0.18)"
        },
        pill_fg = if enabled { "#34d399" } else { "#fbbf24" },
        rec_lbl = if enabled { "ON" } else { "OFF" },
        body_esc = escape_html(&text_body),
    )
}
