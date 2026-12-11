// Prompt: prompts/cli/metrics-model.prompt.md

//! Clean, aligned terminal and Markdown table formatters (zero targets).

use super::model::{MetricsCountSummary, UniversalMetricsReport};
use super::window::format_header_date;
use crate::core::tz::parse_timestamp_ms;

fn fmt_pct(pct: Option<f64>, num: u64, den: u64) -> String {
    match pct {
        None => format!("n/a ({num}/{den})"),
        Some(v) => format!("{v:.1}% ({num}/{den})"),
    }
}

fn paren_pct(pct: Option<f64>) -> String {
    match pct {
        None => "(n/a)".to_string(),
        Some(v) => format!("({v:.1}%)"),
    }
}

fn fmt_count_pct_plain(count: u64, pct: Option<f64>) -> String {
    format!("{count} {}", paren_pct(pct))
}

fn format_count_pct_col(pairs: &[(u64, Option<f64>)]) -> Vec<String> {
    let num_w = pairs
        .iter()
        .map(|(n, _)| n.to_string().len())
        .max()
        .unwrap_or(1)
        .max(1);
    let pct_w = pairs
        .iter()
        .map(|(_, p)| paren_pct(*p).len())
        .max()
        .unwrap_or(5)
        .max(5);
    pairs
        .iter()
        .map(|(n, p)| {
            let ns = n.to_string();
            let ps = paren_pct(*p);
            format!("{ns:>num_w$} {ps:>pct_w$}")
        })
        .collect()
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

fn has_out_of_scope(report: &UniversalMetricsReport) -> bool {
    report.totals.out_of_scope > 0
        || report.runs.counts.out_of_scope > 0
        || report.windows.iter().any(|w| w.counts.out_of_scope > 0)
}

fn build_text_table(
    first_header: &str,
    items: &[(&str, &MetricsCountSummary)],
    show_oos: bool,
) -> String {
    let mut headers = vec![
        first_header,
        "Pool",
        "Taken(%P)",
        "PRs(%T)",
        "Merged(%T)",
        "In Review",
        "Regressions",
    ];
    let mut align = vec![false, true, true, true, true, true, true];
    if show_oos {
        headers.push("Out of Scope");
        align.push(true);
    }
    let taken_pairs: Vec<(u64, Option<f64>)> = items
        .iter()
        .map(|(_, c)| (c.taken, c.taken_pct_of_pool))
        .collect();
    let prs_pairs: Vec<(u64, Option<f64>)> = items
        .iter()
        .map(|(_, c)| (c.opened, c.pr_rate_taken_pct))
        .collect();
    let merged_pairs: Vec<(u64, Option<f64>)> = items
        .iter()
        .map(|(_, c)| (c.merged, c.merge_rate_taken_pct))
        .collect();
    let reg_pairs: Vec<(u64, Option<f64>)> = items
        .iter()
        .map(|(_, c)| (c.reverted, c.regression_rate_pct))
        .collect();

    let taken_col = format_count_pct_col(&taken_pairs);
    let prs_col = format_count_pct_col(&prs_pairs);
    let merged_col = format_count_pct_col(&merged_pairs);
    let reg_col = format_count_pct_col(&reg_pairs);

    let rows: Vec<Vec<String>> = items
        .iter()
        .enumerate()
        .map(|(i, (lbl, c))| {
            let mut row = vec![
                (*lbl).to_string(),
                c.pool
                    .map(|p| p.to_string())
                    .unwrap_or_else(|| "-".to_string()),
                taken_col[i].clone(),
                prs_col[i].clone(),
                merged_col[i].clone(),
                c.in_review.to_string(),
                reg_col[i].clone(),
            ];
            if show_oos {
                row.push(c.out_of_scope.to_string());
            }
            row
        })
        .collect();
    render_aligned_table(&headers, &rows, &align)
}

fn header_line(report: &UniversalMetricsReport) -> String {
    let date_label = parse_timestamp_ms(&report.generated_at)
        .map(|ms| format_header_date(ms, &report.window.timezone))
        .unwrap_or_default();
    let scope_tag = if report.scope == "all" {
        " · all PRs"
    } else {
        ""
    };
    let open_tag = report
        .open_issues
        .map(|n| format!(" · Open now: {n}"))
        .unwrap_or_default();
    format!(
        "PDD Metrics · {} · {date_label} ({} {}){scope_tag}{open_tag}",
        report.repos.join(", "),
        report.window.day_boundary_label,
        report.window.timezone_label,
    )
}

pub fn format_universal_metrics_text(report: &UniversalMetricsReport) -> String {
    format_universal_metrics_text_with_options(report, false)
}

pub fn format_universal_metrics_text_with_options(
    report: &UniversalMetricsReport,
    details: bool,
) -> String {
    let show_oos = has_out_of_scope(report);
    let mut table_items: Vec<(&str, &MetricsCountSummary)> = report
        .windows
        .iter()
        .map(|w| (w.label.as_str(), &w.counts))
        .collect();
    if report.windows.len() > 1 {
        table_items.push(("Total", &report.totals));
    }

    let mut lines = vec![
        header_line(report),
        String::new(),
        build_text_table("Window", &table_items, show_oos),
    ];

    if report.by_repo.len() > 1 {
        let repo_items: Vec<(&str, &MetricsCountSummary)> = report
            .by_repo
            .iter()
            .map(|r| (r.repo.as_str(), &r.counts))
            .collect();
        lines.push(String::new());
        lines.push("By Repository".to_string());
        lines.push(build_text_table("Repo", &repo_items, show_oos));
    }
    if report.totals.closed_unmerged > 0 {
        lines.push(String::new());
        lines.push(format!(
            "Closed unmerged: {} · Merged/decided: {}",
            report.totals.closed_unmerged,
            fmt_pct(
                report.totals.merge_rate_decided_pct,
                report.totals.merged,
                report.totals.decided
            )
        ));
    }
    let regressed: Vec<_> = report.prs.iter().filter(|p| p.reverted).collect();
    if !regressed.is_empty() && !details {
        let refs: Vec<String> = regressed
            .iter()
            .map(|p| {
                let r = if report.repos.len() > 1 {
                    format!("{}#{}", p.repo, p.number)
                } else {
                    format!("#{}", p.number)
                };
                format!("{r} ({})", p.url)
            })
            .collect();
        lines.push(String::new());
        lines.push(format!(
            "Regressions ({}): {}",
            regressed.len(),
            refs.join(", ")
        ));
    }
    if report.runs.ledger_available {
        let r = &report.runs.counts;
        let other_part = if r.other > 0 {
            format!(" · other={}", r.other)
        } else {
            String::new()
        };
        lines.push(String::new());
        lines.push(format!(
            "Run Outcomes (local ledger · {} run{} · {} eligible)",
            r.total,
            if r.total == 1 { "" } else { "s" },
            r.eligible
        ));
        lines.push(format!(
            "  pr-opened={} · already-fixed={} · needs-person={} · verify-hold={} · repair-exhausted={} · failed={} · out-of-scope={}{other_part}",
            r.pr_opened, r.already_fixed, r.needs_person, r.verify_hold, r.repair_exhausted, r.failed, r.out_of_scope
        ));
        lines.push(format!(
            "  PR rate (eligible):    {}",
            fmt_pct(r.pr_rate_eligible_pct, r.pr_opened, r.eligible)
        ));
    }
    if details {
        if !report.prs.is_empty() {
            lines.push(String::new());
            lines.push(format!("PRs ({})", report.prs.len()));
            for p in &report.prs {
                let ref_txt = if report.repos.len() > 1 {
                    format!("{}#{}", p.repo, p.number)
                } else {
                    format!("#{}", p.number)
                };
                let title = if p.title.chars().count() > 68 {
                    let head: String = p.title.chars().take(65).collect();
                    format!("{head}...")
                } else {
                    p.title.clone()
                };
                let badge = format!("[{}]", if p.reverted { "reverted" } else { &p.state });
                lines.push(format!("  {ref_txt}  {badge:<10}  {title}  {}", p.url));
            }
        } else {
            lines.push(String::new());
            lines.push("PRs: none opened in this window.".to_string());
        }
    }
    let ledger_desc = if report.sources.ledger == "present" {
        "present"
    } else {
        "not present on this machine"
    };
    lines.push(String::new());
    lines.push(format!(
        "Sources: GitHub API ({}) · Local ledger ({ledger_desc})",
        report.sources.github
    ));
    for w in &report.sources.warnings {
        lines.push(format!("Note: {w}"));
    }
    lines.join("\n")
}

pub fn format_universal_metrics_markdown(report: &UniversalMetricsReport) -> String {
    format_universal_metrics_markdown_with_options(report, false)
}

pub fn format_universal_metrics_markdown_with_options(
    report: &UniversalMetricsReport,
    details: bool,
) -> String {
    let show_oos = has_out_of_scope(report);
    let md_row = |label: &str, r: &MetricsCountSummary, bold: bool| -> String {
        let wrap = |v: String| if bold { format!("**{v}**") } else { v };
        let mut cells = vec![
            wrap(label.to_string()),
            wrap(
                r.pool
                    .map(|p| p.to_string())
                    .unwrap_or_else(|| "-".to_string()),
            ),
            wrap(fmt_count_pct_plain(r.taken, r.taken_pct_of_pool)),
            wrap(fmt_count_pct_plain(r.opened, r.pr_rate_taken_pct)),
            wrap(fmt_count_pct_plain(r.merged, r.merge_rate_taken_pct)),
            wrap(r.in_review.to_string()),
            wrap(fmt_count_pct_plain(r.reverted, r.regression_rate_pct)),
        ];
        if show_oos {
            cells.push(wrap(r.out_of_scope.to_string()));
        }
        format!("| {} |", cells.join(" | "))
    };
    let mut cols = vec![
        "Pool",
        "Taken(%P)",
        "PRs(%T)",
        "Merged(%T)",
        "In Review",
        "Regressions",
    ];
    if show_oos {
        cols.push("Out of Scope");
    }
    let sep = format!(
        "|---|{}|",
        cols.iter().map(|_| "---:").collect::<Vec<_>>().join("|")
    );
    let mut lines = vec![
        format!("**{}**", header_line(report)),
        String::new(),
        format!("| Window | {} |", cols.join(" | ")),
        sep.clone(),
    ];
    for w in &report.windows {
        lines.push(md_row(&w.label, &w.counts, false));
    }
    if report.windows.len() > 1 {
        lines.push(md_row("Total", &report.totals, true));
    }
    if report.by_repo.len() > 1 {
        lines.push(String::new());
        lines.push(format!("| Repository | {} |", cols.join(" | ")));
        lines.push(sep);
        for r in &report.by_repo {
            lines.push(md_row(&format!("`{}`", r.repo), &r.counts, false));
        }
    }
    if report.runs.ledger_available {
        let r = &report.runs.counts;
        let other_part = if r.other > 0 {
            format!(" · {} other", r.other)
        } else {
            String::new()
        };
        lines.push(String::new());
        lines.push(format!(
            "**Runs ({}, {} eligible · PR rate {}):** {} pr-opened · {} already-fixed · {} needs-person · {} verify-hold · {} repair-exhausted · {} failed · {} out-of-scope{other_part}",
            r.total,
            r.eligible,
            fmt_pct(r.pr_rate_eligible_pct, r.pr_opened, r.eligible),
            r.pr_opened,
            r.already_fixed,
            r.needs_person,
            r.verify_hold,
            r.repair_exhausted,
            r.failed,
            r.out_of_scope
        ));
    }
    if details {
        if !report.prs.is_empty() {
            lines.push(String::new());
            lines.push(format!("**PRs ({}):**", report.prs.len()));
            for p in &report.prs {
                let ref_txt = if report.repos.len() > 1 {
                    format!("{}#{}", p.repo, p.number)
                } else {
                    format!("#{}", p.number)
                };
                let st = if p.reverted { "reverted" } else { &p.state };
                lines.push(format!("- {ref_txt} (`{st}`) — {} ({})", p.title, p.url));
            }
        } else {
            lines.push(String::new());
            lines.push("No PRs opened in this window.".to_string());
        }
    }
    lines.join("\n")
}
