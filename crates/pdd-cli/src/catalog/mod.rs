// Prompt: prompts/cli/command-catalog.prompt.md

//! Public CLI command catalog, help text, retired command guidance, and help renderer.

mod help_data;
mod routes;

pub use help_data::{
    focused_command_help, HELP_ADVANCED_GROUP, HELP_CLOSING_LINES, HELP_FOCUSED_LINES, HELP_GROUPS,
    HELP_HEADING, HELP_LEARN_LINES, HELP_PROMPTING_LINES, HELP_QUICK_START, HELP_USAGE_LINE,
    REMOVED_COMMANDS,
};

pub const NAME_TEST: &str = "test";
pub const NAME_LINT: &str = "lint";
pub const NAME_RUN: &str = "run";

pub const BUNDLED_WORKFLOW_NAMES: &[&str] = &["feature", "bug", "small-change", "product"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptionKind {
    Flag,
    Text,
    RepeatText,
    OptionalText,
    Value(&'static [&'static str]),
    Integer { min: i64, max: i64 },
    OptionalInteger { min: i64, max: i64, default: i64 },
    Uuid,
    UuidOrBatch,
}

#[derive(Debug, Clone, Copy)]
pub struct OptionSpec {
    pub name: &'static str,
    pub kind: OptionKind,
    pub hidden: bool,
    pub completion_choices: Option<&'static [&'static str]>,
}

impl OptionSpec {
    pub const fn flag(name: &'static str) -> Self {
        Self {
            name,
            kind: OptionKind::Flag,
            hidden: false,
            completion_choices: None,
        }
    }

    pub const fn hidden_flag(name: &'static str) -> Self {
        Self {
            name,
            kind: OptionKind::Flag,
            hidden: true,
            completion_choices: None,
        }
    }

    pub const fn text(name: &'static str) -> Self {
        Self {
            name,
            kind: OptionKind::Text,
            hidden: false,
            completion_choices: None,
        }
    }

    pub const fn repeatable_text(name: &'static str) -> Self {
        Self {
            name,
            kind: OptionKind::RepeatText,
            hidden: false,
            completion_choices: None,
        }
    }

    pub const fn hidden_text(name: &'static str) -> Self {
        Self {
            name,
            kind: OptionKind::Text,
            hidden: true,
            completion_choices: None,
        }
    }

    pub const fn text_with_choices(name: &'static str, choices: &'static [&'static str]) -> Self {
        Self {
            name,
            kind: OptionKind::Text,
            hidden: false,
            completion_choices: Some(choices),
        }
    }

    pub const fn optional_text(name: &'static str) -> Self {
        Self {
            name,
            kind: OptionKind::OptionalText,
            hidden: false,
            completion_choices: None,
        }
    }

    pub const fn hidden_optional_text(name: &'static str) -> Self {
        Self {
            name,
            kind: OptionKind::OptionalText,
            hidden: true,
            completion_choices: None,
        }
    }

    pub const fn value(name: &'static str, choices: &'static [&'static str]) -> Self {
        Self {
            name,
            kind: OptionKind::Value(choices),
            hidden: false,
            completion_choices: Some(choices),
        }
    }

    pub const fn hidden_value(name: &'static str, choices: &'static [&'static str]) -> Self {
        Self {
            name,
            kind: OptionKind::Value(choices),
            hidden: true,
            completion_choices: Some(choices),
        }
    }

    pub const fn integer(name: &'static str, min: i64, max: i64) -> Self {
        Self {
            name,
            kind: OptionKind::Integer { min, max },
            hidden: false,
            completion_choices: None,
        }
    }

    pub const fn hidden_integer(name: &'static str, min: i64, max: i64) -> Self {
        Self {
            name,
            kind: OptionKind::Integer { min, max },
            hidden: true,
            completion_choices: None,
        }
    }

    pub const fn optional_integer(name: &'static str, min: i64, max: i64, default: i64) -> Self {
        Self {
            name,
            kind: OptionKind::OptionalInteger { min, max, default },
            hidden: false,
            completion_choices: None,
        }
    }

    pub const fn hidden_uuid(name: &'static str) -> Self {
        Self {
            name,
            kind: OptionKind::Uuid,
            hidden: true,
            completion_choices: None,
        }
    }

    pub const fn uuid_or_batch(name: &'static str) -> Self {
        Self {
            name,
            kind: OptionKind::UuidOrBatch,
            hidden: false,
            completion_choices: None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OperandType {
    Text,
    TextWithChoices(&'static [&'static str]),
    Issue,
    Choice(&'static [&'static str]),
}

#[derive(Debug, Clone, Copy)]
pub struct OperandSpec {
    pub name: &'static str,
    pub ty: OperandType,
    pub optional: bool,
    pub repeat: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct HelpForm {
    pub form: &'static str,
    pub description: &'static str,
}

#[derive(Debug, Clone, Copy)]
pub struct RouteSpec {
    pub id: &'static str,
    pub prefix: &'static [&'static str],
    pub local: &'static str,
    pub quiet: &'static [&'static str],
    pub removed: &'static [&'static str],
    pub implies: &'static [&'static str],
    pub passthrough: bool,
    pub topics: &'static [&'static str],
    pub operands: &'static [OperandSpec],
    pub options: &'static [OptionSpec],
    pub forms: &'static [HelpForm],
    pub hidden_forms: &'static [HelpForm],
}

#[derive(Debug, Clone, Copy)]
pub struct RemovedCommand {
    pub words: &'static [&'static str],
    pub message: &'static str,
}

pub struct HelpGroup {
    pub title: &'static str,
    pub lines: &'static [&'static str],
}

pub fn public_command_routes() -> &'static [RouteSpec] {
    routes::PUBLIC_ROUTES
}

fn package_doc_paths(package_root: &str) -> Option<(String, String)> {
    let trimmed = package_root.trim_end_matches(['/', '\\']);
    if trimmed.is_empty() {
        return None;
    }
    Some((
        format!("{trimmed}/skills/pdd/SKILL.md"),
        format!("{trimmed}/skills/pdd/references/prompting.md"),
    ))
}

pub fn render_topic(topic: &str, package_root: &str) -> String {
    let paths = package_doc_paths(package_root);
    let docs = paths.as_ref().map(|(s, g)| (s.as_str(), g.as_str()));
    render_topic_with_docs(topic, docs)
}

pub(crate) fn render_topic_with_docs(_topic: &str, docs: Option<(&str, &str)>) -> String {
    let mut lines = vec![HELP_HEADING.to_string(), String::new()];
    lines.extend(HELP_PROMPTING_LINES.iter().map(|s| (*s).to_string()));
    lines.push(String::new());
    match docs {
        Some((skill, guide)) => {
            lines.push(format!("Skill: {skill}"));
            lines.push(format!("Prompting guide: {guide}"));
        }
        None => {
            lines
                .push("Run `pdd setup` to install the /pdd skill and prompting guide.".to_string());
        }
    }
    lines.join("\n")
}

fn tokenize_help_form(form: &str) -> Vec<String> {
    let mut units = Vec::new();
    let mut cur = String::new();
    let mut depth = 0usize;
    for ch in form.trim().chars() {
        if ch == '[' {
            depth += 1;
            cur.push(ch);
            continue;
        }
        if ch == ']' {
            depth = depth.saturating_sub(1);
            cur.push(ch);
            continue;
        }
        if ch.is_whitespace() && depth == 0 {
            if !cur.is_empty() {
                units.push(std::mem::take(&mut cur));
            }
            continue;
        }
        cur.push(ch);
    }
    if !cur.is_empty() {
        units.push(cur);
    }
    units
}

fn wrap_help_form(form: &str, width: usize) -> Vec<String> {
    let first_indent = "  ";
    let cont_indent = "      ";
    let mut lines: Vec<String> = Vec::new();
    let mut line = String::new();
    let flush = |line: &mut String, lines: &mut Vec<String>| {
        if line.is_empty() {
            return;
        }
        let indent = if lines.is_empty() {
            first_indent
        } else {
            cont_indent
        };
        lines.push(format!("{indent}{line}"));
        line.clear();
    };
    for unit in tokenize_help_form(form) {
        let indent = if lines.is_empty() {
            first_indent
        } else {
            cont_indent
        };
        let max_body = width.saturating_sub(indent.len());
        if line.is_empty() && unit.len() <= max_body {
            line = unit;
            continue;
        }
        if !line.is_empty() && line.len() + 1 + unit.len() <= max_body {
            line.push(' ');
            line.push_str(&unit);
            continue;
        }
        flush(&mut line, &mut lines);
        let next_max = width.saturating_sub(cont_indent.len());
        if unit.len() <= next_max || !unit.contains('|') {
            line = unit;
            continue;
        }
        let parts: Vec<&str> = unit.split('|').collect();
        let mut chunk = String::new();
        for (i, part) in parts.iter().enumerate() {
            let sep = if i + 1 < parts.len() { "|" } else { "" };
            let seg = format!("{part}{sep}");
            if chunk.is_empty() {
                chunk = seg;
                continue;
            }
            if chunk.len() + seg.len() <= next_max {
                chunk.push_str(&seg);
            } else {
                let ind = if lines.is_empty() {
                    first_indent
                } else {
                    cont_indent
                };
                lines.push(format!("{ind}{chunk}"));
                chunk = seg;
            }
        }
        line = chunk;
    }
    flush(&mut line, &mut lines);
    lines
}

fn wrap_help_description(text: &str, width: usize, indent: &str) -> Vec<String> {
    let mut out = Vec::new();
    for raw_line in text.split('\n') {
        if raw_line.trim().is_empty() {
            out.push(String::new());
            continue;
        }
        if raw_line.starts_with("pdd ") || raw_line.starts_with('<') {
            out.push(format!("{indent}{raw_line}"));
            continue;
        }
        let mut line = String::new();
        for word in raw_line.split_whitespace() {
            if line.is_empty() {
                line.push_str(word);
                continue;
            }
            if line.len() + 1 + word.len() <= width {
                line.push(' ');
                line.push_str(word);
            } else {
                out.push(format!("{indent}{line}"));
                line = word.to_string();
            }
        }
        if !line.is_empty() {
            out.push(format!("{indent}{line}"));
        }
    }
    out
}

pub fn render_help(prefix: &[String], package_root: &str) -> String {
    render_help_with_options(prefix, package_root, false)
}

pub fn render_help_with_options(prefix: &[String], package_root: &str, show_all: bool) -> String {
    let paths = package_doc_paths(package_root);
    let docs = paths.as_ref().map(|(s, g)| (s.as_str(), g.as_str()));
    render_help_with_docs_and_options(prefix, docs, show_all)
}

pub(crate) fn render_help_with_docs_and_options(
    prefix: &[String],
    _docs: Option<(&str, &str)>,
    show_all: bool,
) -> String {
    let routes = public_command_routes();
    if !prefix.is_empty() {
        let focused_key = prefix.join(" ");
        if !show_all {
            if let Some(template) = focused_command_help(&focused_key) {
                return template.to_string();
            }
        }
        let rows: Vec<&HelpForm> = if prefix.len() == 1 && (prefix[0] == "." || prefix[0] == "run")
        {
            let mut v: Vec<&HelpForm> = Vec::new();
            for id in ["run", "try"] {
                if let Some(r) = routes.iter().find(|r| r.id == id) {
                    v.extend(r.forms.iter());
                    if show_all {
                        v.extend(r.hidden_forms.iter());
                    }
                }
            }
            v
        } else {
            let mut matched: Vec<&HelpForm> = routes
                .iter()
                .flat_map(|r| {
                    let hidden_slice: &[HelpForm] = if show_all { r.hidden_forms } else { &[] };
                    r.forms.iter().chain(hidden_slice.iter())
                })
                .filter(|f| {
                    let tokens: Vec<&str> = f
                        .form
                        .strip_prefix("pdd ")
                        .unwrap_or("")
                        .split_whitespace()
                        .collect();
                    prefix
                        .iter()
                        .enumerate()
                        .all(|(i, w)| tokens.get(i).copied() == Some(w.as_str()))
                })
                .collect();
            if prefix.len() == 1 && prefix[0] == "accounts" {
                if let Some(agy_select) = routes
                    .iter()
                    .find(|r| r.id == "agy")
                    .and_then(|r| r.forms.iter().find(|f| f.form.contains("--account")))
                {
                    let insert_at = matched
                        .iter()
                        .position(|f| f.form.starts_with("pdd accounts use "))
                        .map_or(matched.len(), |idx| idx + 1);
                    matched.insert(insert_at, agy_select);
                }
            }
            matched
        };
        let mut out = vec![HELP_HEADING.to_string(), String::new()];
        for (idx, row) in rows.iter().enumerate() {
            if idx > 0 {
                out.push(String::new());
            }
            out.extend(wrap_help_form(row.form, 80));
            out.extend(wrap_help_description(row.description, 76, "    "));
        }
        return out.join("\n");
    }

    let mut hidden_blocks = Vec::new();
    if show_all {
        let mut idx = 0usize;
        for r in routes {
            for f in r.hidden_forms {
                if idx > 0 {
                    hidden_blocks.push(String::new());
                }
                hidden_blocks.extend(wrap_help_form(f.form, 80));
                hidden_blocks.extend(wrap_help_description(f.description, 76, "    "));
                idx += 1;
            }
        }
    }

    let mut out = vec![
        HELP_HEADING.to_string(),
        String::new(),
        HELP_USAGE_LINE.to_string(),
        String::new(),
        "Quick start:".to_string(),
    ];
    out.extend(HELP_QUICK_START.iter().map(|s| (*s).to_string()));
    out.push(String::new());
    for (idx, group) in HELP_GROUPS.iter().enumerate() {
        if idx > 0 {
            out.push(String::new());
        }
        out.push(format!("{}:", group.title));
        out.extend(group.lines.iter().map(|s| (*s).to_string()));
    }
    if show_all {
        out.push(String::new());
        out.push(format!("{}:", HELP_ADVANCED_GROUP.title));
        out.extend(HELP_ADVANCED_GROUP.lines.iter().map(|s| (*s).to_string()));
    }
    if !hidden_blocks.is_empty() {
        out.push(String::new());
        out.push("Compatibility options (--all):".to_string());
        out.extend(hidden_blocks);
    }
    out.push(String::new());
    out.extend(HELP_FOCUSED_LINES.iter().map(|s| (*s).to_string()));
    if !HELP_CLOSING_LINES.is_empty() {
        out.push(String::new());
        out.extend(HELP_CLOSING_LINES.iter().map(|s| (*s).to_string()));
    }
    out.join("\n")
}
