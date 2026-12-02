//! Public CLI command catalog, help text, retired command guidance, and help renderer.

mod routes;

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
}

#[derive(Debug, Clone, Copy)]
pub struct RemovedCommand {
    pub words: &'static [&'static str],
    pub message: &'static str,
}

pub const REMOVED_COMMANDS: &[RemovedCommand] = &[
    RemovedCommand {
        words: &["simulate"],
        message: "pdd simulate was removed. Run pdd <PROMPT.md|STORY> instead.",
    },
    RemovedCommand {
        words: &["sim"],
        message: "pdd sim was removed. Run pdd <PROMPT.md|STORY> instead.",
    },
    RemovedCommand {
        words: &["try"],
        message: "pdd try was removed. Run pdd <PROMPT.md|STORY> instead.",
    },
    RemovedCommand {
        words: &["workflow"],
        message: "pdd workflow was removed. Use /pdd (or $pdd) in your coding agent, pdd prove for base-vs-head proof, or pdd autopilot for headless issue runs.",
    },
    RemovedCommand {
        words: &["approve"],
        message: "pdd approve was removed. Review and approve prompt changes directly in chat or GitHub PR review.",
    },
];

pub const HELP_HEADING: &str = "PDD: prompt-driven development for your coding agent.";
pub const HELP_USAGE_LINE: &str =
    "Usage: pdd <PROMPT.md|STORY|.> [args...]  |  pdd <command> [options]";

pub const HELP_QUICK_START: &[&str] = &[
    "  1. pdd setup                   Install /pdd skill & MCP tools (once).",
    "  2. pdd init                    Add the 4-line PDD block to this repo.",
    "  3. /pdd <task>                 Ask Claude Code (/pdd) or Codex ($pdd).",
    "  4. pdd prove                   Verify lint, tests, and real user paths.",
];

pub struct HelpGroup {
    pub title: &'static str,
    pub lines: &'static [&'static str],
}

pub const HELP_GROUPS: &[HelpGroup] = &[
    HelpGroup {
        title: "Core PDD workflow",
        lines: &[
            "  pdd <PROMPT.md|STORY|.>        Run prompts on the Prompt Interpreter.",
            "  pdd status [--changed]         Offline prompts, Stories & Feature Map.",
            "  pdd lint [STORY] [--diff]      Offline structural, SVG & diff lint.",
            "  pdd lint --ai [STORY] [--diff] Advisory read-only AI prompt lint.",
            "  pdd vector export [INPUT]      Export formal cases/ITF to Short JSON.",
            "  pdd prove [--base REF]         Run lint, tests & Feature Map recipes.",
            "  pdd test [STORY...]            Run Story tests on the PDD interpreter.",
            "  pdd update [FILE...]           Check changed code vs owning prompts.",
            "  pdd files [--json]             List prompts, Stories, tests & refusals.",
            "  pdd owner PATH...              Show which prompt owns each file.",
            "  pdd contracts [sync]           List or sync shared record schemas.",
            "  pdd jobs                       List active local interpreter jobs.",
            "  pdd mcp                        Serve repository Prompt Interpreter MCP.",
            "  pdd upgrade [--main]           Update global pdd & installed /pdd skill.",
            "  pdd doctor [--json]            Check CLI, PATH, skills, MCP & gh health.",
        ],
    },
    HelpGroup {
        title: "Product & graph (pdd product --help)",
        lines: &[
            "  pdd product status|next        Inspect multi-part plan & ready waves.",
            "  pdd product start RUN          Prepare scoped run issue & /pdd handoff.",
            "  pdd product contracts          List shared records and stale Stories.",
            "  pdd graph [--open]             Inspect or open issue dependency graph.",
        ],
    },
    HelpGroup {
        title: "Autopilot (pdd autopilot --help)",
        lines: &[
            "  pdd autopilot start|stop       Start or stop Autopilot for this repo.",
            "  pdd autopilot status           Show mode, runner, breaker & ledger.",
            "  pdd autopilot tick [--issue N] Run one bounded issue or PR tick.",
            "  pdd autopilot cluster          Plan backlog bundles & blocked-by links.",
            "  pdd autopilot investigate      Audit post-merge health & circuit breaker.",
            "  pdd autopilot eject PLAYBOOK   Copy a bundled playbook into this repo.",
            "  pdd metrics [--window DUR]     Measure Autopilot PR quality & merge rate.",
        ],
    },
    HelpGroup {
        title: "Cloud accounts (pdd accounts --help)",
        lines: &[
            "  pdd accounts [list|status]     Show enrolled/shared Codex & Claude.",
            "  pdd accounts add|import        Add or import a Codex or Claude login.",
            "  pdd accounts use|next|sync     Switch or refresh active managed login.",
            "  pdd accounts share|auto        Share logins or toggle auto-switch.",
        ],
    },
    HelpGroup {
        title: "Shell & help",
        lines: &[
            "  pdd completion bash|zsh        Print shell tab-completion script.",
            "  pdd help prompting             Show the 6-step PDD authoring guide.",
            "  pdd --version, pdd -V, pdd -VV Show CLI version & interpreter build.",
        ],
    },
];

pub const HELP_FOCUSED_LINES: &[&str] = &[
    "Run pdd <command> --help for full options (for example, pdd test --help,",
    "pdd prove --help, pdd . --help, or pdd autopilot --help).",
];

pub const HELP_CLOSING_LINES: &[&str] = &[
    "Open Codex ($pdd) or Claude Code (/pdd) to plan products, build features,",
    "fix bugs, or make small changes. pdd has no merge command; Autopilot auto",
    "mode merges only after CI, review, tests, and evidence checks pass.",
];

pub const HELP_LEARN_LINES: &[&str] = &[
    "Learn PDD: run pdd help prompting, or read the skill and prompting guide.",
    "Skill: PACKAGE_ROOT/skills/pdd/SKILL.md",
    "Prompting guide: PACKAGE_ROOT/skills/pdd/references/prompting.md",
];

pub const HELP_PROMPTING_LINES: &[&str] = &[
    "In PDD, prompts are the source. Code follows the prompts.",
    "1. Orient: run pdd status [--changed] for prompts, Stories, and Feature Map.",
    "2. Prompt: prompts/NAME.prompt.md — plain English rules + ## Dependencies.",
    "3. Story & Test: user_stories/STORY.md (## Acceptance criteria) +",
    "   tests/STORY.json (or tests/runtime/ when native tests live in tests/).",
    "4. Check: run pdd lint first (offline, 0 AI), then pdd test STORY.",
    "5. Review: review each changed prompt in chat or GitHub PR review.",
    "6. Build & Prove: code from approved prompts, then run pdd prove.",
];

pub fn public_command_routes() -> &'static [RouteSpec] {
    routes::PUBLIC_ROUTES
}

fn doc_learn_lines(docs: Option<(&str, &str)>) -> Vec<String> {
    match docs {
        Some((skill, guide)) => vec![
            HELP_LEARN_LINES[0].to_string(),
            format!("Skill: {skill}"),
            format!("Prompting guide: {guide}"),
        ],
        None => vec![
            "Learn PDD: run pdd help prompting, or run `pdd setup` to install the /pdd skill and prompting guide."
                .to_string(),
        ],
    }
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
    let paths = package_doc_paths(package_root);
    let docs = paths.as_ref().map(|(s, g)| (s.as_str(), g.as_str()));
    render_help_with_docs(prefix, docs)
}

pub(crate) fn render_help_with_docs(prefix: &[String], docs: Option<(&str, &str)>) -> String {
    if !prefix.is_empty() {
        let routes = public_command_routes();
        let rows: Vec<&HelpForm> = if prefix.len() == 1 && prefix[0] == "." {
            routes
                .iter()
                .find(|r| r.id == "try")
                .map(|r| r.forms.iter().collect())
                .unwrap_or_default()
        } else {
            routes
                .iter()
                .flat_map(|r| r.forms.iter())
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
                .collect()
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
    out.push(String::new());
    out.extend(HELP_FOCUSED_LINES.iter().map(|s| (*s).to_string()));
    out.extend(doc_learn_lines(docs));
    out.push(String::new());
    out.extend(HELP_CLOSING_LINES.iter().map(|s| (*s).to_string()));
    out.join("\n")
}
