// Prompt: prompts/cli/usage-telemetry.prompt.md

//! Plain-text and Markdown formatters for `pdd usage` / `pdd metrics --runtime` (`pdd.usage.v1`).

use super::model::UsageReport;

fn fmt_int(n: u64) -> String {
    let s = n.to_string();
    let mut out = String::with_capacity(s.len() + s.len() / 3);
    for (idx, ch) in s.chars().rev().enumerate() {
        if idx > 0 && idx % 3 == 0 {
            out.push(',');
        }
        out.push(ch);
    }
    out.chars().rev().collect()
}

fn fmt_pct(pct: Option<f64>) -> String {
    match pct {
        Some(v) => format!("{v:.1}%"),
        None => "n/a".to_string(),
    }
}

fn fmt_secs(secs: Option<f64>) -> String {
    match secs {
        Some(v) => format!("{v:.1}s"),
        None => "n/a".to_string(),
    }
}

fn fmt_usd(usd: f64) -> String {
    format!("${usd:.4}")
}

fn render_aligned_table(headers: &[&str], rows: &[Vec<String>], align_right: &[bool]) -> String {
    let mut widths: Vec<usize> = headers.iter().map(|h| h.len()).collect();
    for r in rows {
        for (i, cell) in r.iter().enumerate() {
            if i < widths.len() {
                widths[i] = widths[i].max(cell.len());
            }
        }
    }
    let fmt = |cells: &[String]| -> String {
        let mut out = String::new();
        for (i, cell) in cells.iter().enumerate() {
            if i > 0 {
                out.push_str("  ");
            }
            let w = widths.get(i).copied().unwrap_or(0);
            if align_right.get(i).copied().unwrap_or(false) {
                out.push_str(&format!("{cell:>w$}"));
            } else {
                out.push_str(&format!("{cell:<w$}"));
            }
        }
        out.trim_end().to_string()
    };
    let h_cells: Vec<String> = headers.iter().map(|h| (*h).to_string()).collect();
    let mut lines = vec![fmt(&h_cells)];
    for r in rows {
        lines.push(fmt(r));
    }
    lines.join("\n")
}

fn header_line(report: &UsageReport) -> String {
    let scope_tag = if report.scope == "all" {
        "all repositories"
    } else {
        "current repo (all worktrees)"
    };
    let window_tag = report
        .window
        .as_ref()
        .map(|w| format!(" · {} ({})", w.label, w.timezone))
        .unwrap_or_else(|| " · all time".to_string());
    format!(
        "PDD Usage · {scope_tag}{window_tag} · {} batch{} · {} worktree{}",
        fmt_int(report.batches),
        if report.batches == 1 { "" } else { "es" },
        fmt_int(report.worktrees_indexed),
        if report.worktrees_indexed == 1 {
            ""
        } else {
            "s"
        },
    )
}

pub fn format_usage_text(report: &UsageReport) -> String {
    let mut lines = vec![header_line(report)];
    if report.batches == 0 {
        lines.push(String::new());
        lines.push(
            "No local hosted test batches found for this scope. Run `pdd test` or pass `--all`."
                .to_string(),
        );
        if report.skipped_batches > 0 {
            lines.push(format!(
                "Skipped unreadable batches: {}",
                report.skipped_batches
            ));
        }
        return lines.join("\n");
    }

    let o = &report.outcomes;
    lines.push(String::new());
    lines.push(format!(
        "Outcomes ({} checks · {} cached)",
        fmt_int(o.total),
        fmt_int(o.cached_rows)
    ));
    lines.push(format!(
        "  passed={} ({}) · failed={} ({}) · refused={} ({}) · budget-exceeded={} ({}) · not-run={}",
        fmt_int(o.passed),
        fmt_pct(o.pass_rate_pct),
        fmt_int(o.failed),
        fmt_pct(o.fail_rate_pct),
        fmt_int(o.refused),
        fmt_pct(o.refusal_rate_pct),
        fmt_int(o.budget_exceeded),
        fmt_pct(o.budget_exceeded_rate_pct),
        fmt_int(o.not_run),
    ));

    let t = &report.tokens;
    lines.push(String::new());
    lines.push("Tokens & Estimated Cost".to_string());
    lines.push(format!(
        "  AI calls: {} (first-try={}, retries={}, unmetered={})",
        fmt_int(t.ai_calls),
        fmt_int(t.first_try_calls),
        fmt_int(t.retry_calls),
        fmt_int(t.unmetered_calls),
    ));
    lines.push(format!(
        "  Tokens:   input={} (cached={} [{}], uncached={}) · output={} · total={}",
        fmt_int(t.input_tokens),
        fmt_int(t.cached_input_tokens),
        fmt_pct(t.cache_hit_pct),
        fmt_int(t.uncached_input_tokens),
        fmt_int(t.output_tokens),
        fmt_int(t.total_tokens),
    ));
    lines.push(format!(
        "  Spend:    weighted={} · est. cost={} · retry-waste={} tok",
        fmt_int(t.weighted_tokens),
        fmt_usd(t.estimated_cost_usd),
        fmt_int(t.wasted_retry_tokens),
    ));
    if t.unknown_token_rows > 0 || t.unknown_call_rows > 0 {
        lines.push(format!(
            "  Note:     {} row(s) had unknown token counts, {} row(s) had unknown call counts",
            fmt_int(t.unknown_token_rows),
            fmt_int(t.unknown_call_rows),
        ));
    }

    let l = &report.latency;
    lines.push(String::new());
    lines.push("Latency & Server Time".to_string());
    lines.push(format!(
        "  Wall time: {:.1}s ({:.4} server-hrs) · p50={} · p95={} ({} timed checks)",
        l.wall_seconds,
        l.server_hours,
        fmt_secs(l.p50_seconds),
        fmt_secs(l.p95_seconds),
        fmt_int(l.timed_rows),
    ));

    if !report.by_tier.is_empty() {
        lines.push(String::new());
        lines.push("Model Tiers".to_string());
        let rows: Vec<Vec<String>> = report
            .by_tier
            .iter()
            .map(|r| {
                vec![
                    r.tier.clone(),
                    fmt_int(r.calls),
                    fmt_pct(r.call_share_pct),
                    fmt_int(r.weighted_tokens),
                    fmt_usd(r.estimated_cost_usd),
                ]
            })
            .collect();
        lines.push(render_aligned_table(
            &["Tier", "Calls", "Share", "Weighted Tok", "Est. Cost"],
            &rows,
            &[false, true, true, true, true],
        ));
    }

    if !report.top_stories.is_empty() {
        lines.push(String::new());
        lines.push(format!(
            "Top Stories (by weighted tokens, top {})",
            report.top_stories.len()
        ));
        let rows: Vec<Vec<String>> = report
            .top_stories
            .iter()
            .map(|s| {
                vec![
                    s.story.clone(),
                    fmt_int(s.runs),
                    fmt_int(s.ai_calls),
                    fmt_pct(s.cache_hit_pct),
                    fmt_int(s.weighted_tokens),
                    fmt_usd(s.estimated_cost_usd),
                    fmt_secs(s.p50_seconds),
                    format!("{:.1}s", s.wall_seconds),
                ]
            })
            .collect();
        lines.push(render_aligned_table(
            &[
                "Story",
                "Runs",
                "Calls",
                "Cache%",
                "Weighted Tok",
                "Est. Cost",
                "p50",
                "Wall",
            ],
            &rows,
            &[false, true, true, true, true, true, true, true],
        ));
    }

    if report.skipped_batches > 0 {
        lines.push(String::new());
        lines.push(format!(
            "Note: skipped {} unreadable or malformed batch file(s).",
            report.skipped_batches
        ));
    }

    lines.join("\n")
}

pub fn format_usage_markdown(report: &UsageReport) -> String {
    let mut lines = vec![format!("**{}**", header_line(report))];
    if report.batches == 0 {
        lines.push(String::new());
        lines.push(
            "No local hosted test batches found for this scope. Run `pdd test` or pass `--all`."
                .to_string(),
        );
        return lines.join("\n");
    }

    let o = &report.outcomes;
    let t = &report.tokens;
    let l = &report.latency;

    lines.push(String::new());
    lines.push("| Metric | Value |".to_string());
    lines.push("|---|---:|".to_string());
    lines.push(format!(
        "| Checks (passed / failed / refused / budget-exceeded / not-run) | {} ({} / {} / {} / {} / {}) |",
        fmt_int(o.total),
        fmt_int(o.passed),
        fmt_int(o.failed),
        fmt_int(o.refused),
        fmt_int(o.budget_exceeded),
        fmt_int(o.not_run),
    ));
    lines.push(format!("| Pass rate | {} |", fmt_pct(o.pass_rate_pct)));
    lines.push(format!(
        "| AI calls (first-try / retries / unmetered) | {} ({} / {} / {}) |",
        fmt_int(t.ai_calls),
        fmt_int(t.first_try_calls),
        fmt_int(t.retry_calls),
        fmt_int(t.unmetered_calls),
    ));
    lines.push(format!(
        "| Input / Cached / Output tokens | {} / {} ({}) / {} |",
        fmt_int(t.input_tokens),
        fmt_int(t.cached_input_tokens),
        fmt_pct(t.cache_hit_pct),
        fmt_int(t.output_tokens),
    ));
    lines.push(format!(
        "| Weighted tokens / Est. cost | {} / {} |",
        fmt_int(t.weighted_tokens),
        fmt_usd(t.estimated_cost_usd),
    ));
    lines.push(format!(
        "| Server time (p50 / p95) | {:.1}s ({:.4} hrs) · {} / {} |",
        l.wall_seconds,
        l.server_hours,
        fmt_secs(l.p50_seconds),
        fmt_secs(l.p95_seconds),
    ));

    if !report.by_tier.is_empty() {
        lines.push(String::new());
        lines.push("| Tier | Calls | Share | Weighted Tok | Est. Cost |".to_string());
        lines.push("|---|---:|---:|---:|---:|".to_string());
        for r in &report.by_tier {
            lines.push(format!(
                "| `{}` | {} | {} | {} | {} |",
                r.tier,
                fmt_int(r.calls),
                fmt_pct(r.call_share_pct),
                fmt_int(r.weighted_tokens),
                fmt_usd(r.estimated_cost_usd),
            ));
        }
    }

    if !report.top_stories.is_empty() {
        lines.push(String::new());
        lines.push(
            "| Story | Runs | Calls | Cache% | Weighted Tok | Est. Cost | p50 | Wall |".to_string(),
        );
        lines.push("|---|---:|---:|---:|---:|---:|---:|---:|".to_string());
        for s in &report.top_stories {
            lines.push(format!(
                "| `{}` | {} | {} | {} | {} | {} | {} | {:.1}s |",
                s.story.replace('|', "\\|"),
                fmt_int(s.runs),
                fmt_int(s.ai_calls),
                fmt_pct(s.cache_hit_pct),
                fmt_int(s.weighted_tokens),
                fmt_usd(s.estimated_cost_usd),
                fmt_secs(s.p50_seconds),
                s.wall_seconds,
            ));
        }
    }

    lines.join("\n")
}
