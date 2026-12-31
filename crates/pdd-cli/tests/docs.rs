//! Docs checks: `docs/cli.md` shows every command form of the help catalog, and the README,
//! AGENTS and docs describe pdd as it is now (no history words).
//! Refresh the generated tables with `PDD_WRITE_CLI_DOCS=1 cargo test -p pdd-cli --test docs`.

use pdd_cli::catalog::{public_command_routes, HelpForm, RouteSpec};
use regex::Regex;
use std::fs;
use std::path::{Path, PathBuf};

const GROUPS: &[&str] = &[
    "setup",
    "autopilot",
    "accounts",
    "interpreter",
    "mcp",
    "other",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn route_group(route: &RouteSpec) -> &'static str {
    let id = route.id;
    match id {
        "setup" | "uninstall" | "request-access" | "telemetry" | "init" | "status" | "owner"
        | "update" | "install" | "doctor" => "setup",
        _ if id.starts_with("telemetry.") => "setup",
        "check" | "lint" | "draw" | "prove" | "prove.contrast" | "audit" | "try" => "interpreter",
        "autopilot" | "metrics" => "autopilot",
        "mcp" => "mcp",
        _ if id.starts_with("autopilot.") => "autopilot",
        _ if route.local == "tool"
            || id == "accounts"
            || id.starts_with("accounts.")
            || id == "billing"
            || id.starts_with("billing.") =>
        {
            "accounts"
        }
        _ => "other",
    }
}

fn table(forms: &[&HelpForm]) -> String {
    let cell = |text: &str| {
        text.split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
            .replace('|', "\\|")
    };
    let mut lines = vec![
        "| Command | What it does |".to_string(),
        "|---|---|".to_string(),
    ];
    for form in forms {
        lines.push(format!(
            "| `{}` | {} |",
            cell(form.form),
            cell(form.description)
        ));
    }
    lines.join("\n")
}

/// Replaces the text between each group's markers with its table; returns the stale groups.
fn render(markdown: &str, routes: &[RouteSpec]) -> Result<(String, Vec<&'static str>), String> {
    let mut out = markdown.to_string();
    let mut stale = Vec::new();
    for group in GROUPS {
        let forms: Vec<&HelpForm> = routes
            .iter()
            .filter(|route| route_group(route) == *group)
            .flat_map(|route| route.forms.iter())
            .collect();
        let start = format!("<!-- BEGIN GENERATED: cli-commands:{group} -->");
        let end = format!("<!-- END GENERATED: cli-commands:{group} -->");
        if out.matches(&start).count() != 1 || out.matches(&end).count() != 1 {
            return Err(format!(
                "docs/cli.md needs exactly one {start} and one {end}"
            ));
        }
        let inner_start = out.find(&start).unwrap() + start.len();
        let inner_end = out[inner_start..]
            .find(&end)
            .map(|i| inner_start + i)
            .ok_or_else(|| format!("{end} must follow {start}"))?;
        let next = format!("\n{}\n", table(&forms));
        if out[inner_start..inner_end] != next {
            stale.push(*group);
            out.replace_range(inner_start..inner_end, &next);
        }
    }
    Ok((out, stale))
}

#[test]
fn docs_cli_md_command_tables_match_the_help_catalog() {
    let path = repo_root().join("docs/cli.md");
    let doc = fs::read_to_string(&path).unwrap();
    let (output, stale) = render(&doc, public_command_routes()).unwrap();
    if std::env::var_os("PDD_WRITE_CLI_DOCS").is_some() {
        fs::write(&path, &output).unwrap();
        return;
    }
    assert!(
        stale.is_empty(),
        "docs/cli.md command tables are out of date (groups: {}). Run: PDD_WRITE_CLI_DOCS=1 cargo test -p pdd-cli --test docs",
        stale.join(", ")
    );
}

#[test]
fn docs_cli_md_shows_every_command_form_as_a_code_span() {
    let doc = fs::read_to_string(repo_root().join("docs/cli.md")).unwrap();
    let spans: Vec<String> = Regex::new(r"`([^`\n]+)`")
        .unwrap()
        .captures_iter(&doc)
        .map(|c| c[1].replace("\\|", "|"))
        .collect();
    let missing: Vec<&str> = public_command_routes()
        .iter()
        .flat_map(|route| route.forms.iter().map(|f| f.form))
        .filter(|form| !spans.iter().any(|span| span == form))
        .collect();
    assert!(
        missing.is_empty(),
        "docs/cli.md is missing these forms from pdd --help:\n{}",
        missing.join("\n")
    );
}

#[test]
fn render_finds_and_fixes_a_stale_table() {
    let routes = public_command_routes();
    let read = fs::read_to_string(repo_root().join("docs/cli.md")).unwrap();
    let doc = render(&read, routes).unwrap().0;
    for (from, to) in [
        ("| `pdd init` |", "| `pdd init-stale` |"),
        ("| `pdd codex [ARGS...]` |", "| `pdd codex` |"),
        (
            "|---|---|\n| `pdd mcp",
            "|---|---|\n| `pdd mcp-x` |  |\n| `pdd mcp",
        ),
    ] {
        assert!(doc.contains(from), "fixture text missing: {from}");
        let broken = doc.replacen(from, to, 1);
        let (fixed, stale) = render(&broken, routes).unwrap();
        assert_eq!(stale.len(), 1, "one stale group for {from}");
        assert_eq!(render(&fixed, routes).unwrap().1, Vec::<&str>::new());
        assert_eq!(fixed, doc);
    }
    let unmarked = doc.replace("<!-- END GENERATED: cli-commands:mcp -->", "");
    assert!(render(&unmarked, routes).is_err());
}

fn history_words() -> Regex {
    Regex::new(
    r"(?i:\bno longer\b|\bused to\b|\bwas renamed\b|\bmoved to\b|\bsince 0\.1|\(new\))|\bNew in\b",
)
.unwrap()
}

// The docs describe pdd as it is now, as if this were the first version. History goes only in
// the GitHub release notes. "New in" is case-sensitive, so "a new install" does not match.
#[test]
fn readme_agents_and_docs_contain_no_history_words() {
    let history = history_words();
    let root = repo_root();
    let mut files = vec!["README.md".to_string(), "AGENTS.md".to_string()];
    let mut docs: Vec<String> = fs::read_dir(root.join("docs"))
        .unwrap()
        .filter_map(|entry| entry.ok()?.file_name().into_string().ok())
        .filter(|name| name.ends_with(".md"))
        .map(|name| format!("docs/{name}"))
        .collect();
    docs.sort();
    files.extend(docs);
    let mut found = Vec::new();
    for file in &files {
        let text = fs::read_to_string(root.join(file)).unwrap();
        for (index, line) in text.lines().enumerate() {
            for hit in history.find_iter(line) {
                found.push(format!("{file}:{}: \"{}\"", index + 1, hit.as_str()));
            }
        }
    }
    assert!(
        found.is_empty(),
        "Describe only how pdd works now:\n{}",
        found.join("\n")
    );
}

#[test]
fn history_words_pattern_matches_cousins_and_skips_ordinary_words() {
    let history = history_words();
    for hit in [
        "This is No longer needed.",
        "since 0.1.40 it works",
        "New in this release",
        "pdd lint (new)",
    ] {
        assert!(history.is_match(hit), "{hit}");
    }
    for miss in [
        "a new install",
        "new information",
        "piano longer",
        "unused tool",
    ] {
        assert!(!history.is_match(miss), "{miss}");
    }
}

fn collect_markdown_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| Some(e.ok()?.path())).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            collect_markdown_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("md") {
            out.push(path);
        }
    }
}

#[test]
fn public_autopilot_and_docs_contain_no_internal_leak_tokens() {
    let root = repo_root();
    let leak_re = Regex::new(
        r"(?i:\bserhan\b|\bclaude-opus-5-\d+\b|\bgpt-6\.\d+(?:-\w+)?\b|\brobolectric\b|/Users/serhan\b|/home/ubuntu\b)",
    )
    .unwrap();
    let mut files = Vec::new();
    collect_markdown_files(&root.join("skills/autopilot"), &mut files);
    collect_markdown_files(&root.join("docs"), &mut files);
    assert!(
        !files.is_empty(),
        "expected docs and autopilot markdown files"
    );

    let mut found = Vec::new();
    for abs in &files {
        let rel = abs
            .strip_prefix(&root)
            .unwrap_or(abs)
            .to_string_lossy()
            .replace(char::from(92), "/");
        let text = fs::read_to_string(abs).unwrap();
        for (idx, line) in text.lines().enumerate() {
            for hit in leak_re.find_iter(line) {
                found.push(format!("{rel}:{}: \"{}\"", idx + 1, hit.as_str()));
            }
        }
    }
    assert!(
        found.is_empty(),
        "Internal leak token(s) found in public packaged files:\n{}",
        found.join("\n")
    );
}
