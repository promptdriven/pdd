//! Static help text and retired commands synced 1:1 with `src/command-catalog.mjs`.

use super::{HelpGroup, RemovedCommand};

pub const REMOVED_COMMANDS: &[RemovedCommand] = &[
    RemovedCommand { words: &["simulate"], message: "pdd simulate was removed. Run pdd <PROMPT.md|STORY> instead." },
    RemovedCommand { words: &["sim"], message: "pdd sim was removed. Run pdd <PROMPT.md|STORY> instead." },
    RemovedCommand { words: &["try"], message: "pdd try was removed. Run pdd <PROMPT.md|STORY> instead." },
    RemovedCommand { words: &["workflow"], message: "pdd workflow was removed. Use /pdd (or $pdd) in your coding agent, pdd prove for base-vs-head proof, or pdd autopilot for headless issue runs." },
    RemovedCommand { words: &["approve"], message: "pdd approve was removed. Review and approve prompt changes directly in chat or GitHub PR review." },
    RemovedCommand { words: &["graph"], message: "pdd graph was removed. Use pdd autopilot cluster or GitHub native issue dependencies instead." },
    RemovedCommand { words: &["autopilot", "graph"], message: "pdd autopilot graph was removed. Use pdd autopilot cluster or GitHub native issue dependencies instead." },
    RemovedCommand { words: &["contracts"], message: "pdd contracts was removed. Link contracts/*.md under ## Dependencies and run pdd lint instead." },
    RemovedCommand { words: &["product", "contracts"], message: "pdd product contracts was removed. Link contracts/*.md under ## Dependencies and run pdd lint instead." },
    RemovedCommand { words: &["files"], message: "pdd files was removed. Run pdd status --files instead." },
];

pub const HELP_HEADING: &str = "PDD: prompt-driven development for your coding agent.";
pub const HELP_USAGE_LINE: &str =
    "Usage: pdd <PROMPT.md|STORY|.> [args...]  |  pdd <command> [options]";
pub const HELP_QUICK_START: &[&str] = &[
    "  1. pdd setup                   Install /pdd and offer repo setup.",
    "  2. pdd doctor                  Check Node, PATH, skills, MCP & gh health.",
    "  3. pdd init                    Set up repo instructions explicitly.",
    "  4. /pdd <task>                 Use Claude, Codex ($pdd), Gemini, Antigravity.",
];

pub const HELP_GROUPS: &[HelpGroup] = &[
    HelpGroup {
        title: "Core PDD workflow",
        lines: &[
            "  pdd status [--files|--changed] See prompts, Stories, tests & changed files.",
            "  pdd owner <file...>            Show which prompt owns each file.",
            "  pdd lint [TARGET...] [--diff]  Check prompts, Stories, SVG & diff offline.",
            "  pdd lint --ai [--diff]         AI prompt & Story review (recommended).",
            "  pdd test [STORY...]            Run Story tests on the PDD interpreter.",
            "  pdd <PROMPT.md|STORY|.>        Run prompts live on the Prompt Interpreter.",
            "  pdd prove [--base REF]         Run lint, tests & verify paths before a PR.",
            "  pdd vector export [INPUT]      Export formal cases/ITF to Short JSON.",
            "  pdd update                     Update global pdd & installed /pdd skill.",
            "  pdd request-access [--status]  Join or check the PDD Cloud waitlist.",
            "  pdd uninstall [--dry-run]      Cleanly remove PDD skills, MCP & state.",
        ],
    },
    HelpGroup {
        title: "Product (pdd product --help)",
        lines: &["  pdd product status|next|start  Plan and track multi-part products."],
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
            "  pdd codex [ARGS...]             Launch codex through PDD Cloud.",
            "  pdd claude [ARGS...]            Launch claude through PDD Cloud.",
            "  pdd agy [ARGS...]               Launch agy through PDD Cloud.",
            "  pdd accounts [list|status]     Show enrolled/shared Codex, Claude & agy.",
            "  pdd accounts show LABEL       Show account details and sign-in email.",
            "  pdd accounts add|import        Add or import a Codex, Claude, or agy login.",
            "  pdd accounts use|next|sync     Switch or refresh active managed login.",
            "  pdd accounts share|auto        Share logins or toggle auto-switch.",
            "  pdd accounts interpreter       Toggle Prompt Interpreter access.",
        ],
    },
    HelpGroup {
        title: "Help",
        lines: &[
            "  pdd --version                  Show CLI version.",
            "  pdd help prompting             Show the 6-step PDD authoring guide & paths.",
            "  pdd help all                   Show all commands, including advanced tools.",
        ],
    },
];

pub const HELP_ADVANCED_GROUP: HelpGroup = HelpGroup {
    title: "Advanced & plumbing",
    lines: &[
        "  pdd mcp                        Serve repository Prompt Interpreter MCP.",
        "  pdd jobs                       List active local interpreter jobs.",
        "  pdd jit status|compile|invalidate  Opt-in Client JIT (needs Node 22+).",
        "  pdd completion bash|zsh        Print shell tab-completion script.",
        "  pdd -VV [--verbose] [--json]   Show CLI & interpreter build version.",
    ],
};

pub const HELP_FOCUSED_LINES: &[&str] =
    &["Run pdd <command> --help for options (e.g., pdd test --help, pdd lint --help)."];
pub const HELP_CLOSING_LINES: &[&str] = &[];
pub const HELP_LEARN_LINES: &[&str] = &[
    "Learn PDD: run pdd help prompting, or read the skill and prompting guide.",
    "Skill: PACKAGE_ROOT/skills/pdd/SKILL.md",
    "Prompting guide: PACKAGE_ROOT/skills/pdd/references/prompting.md",
];
pub const HELP_PROMPTING_LINES: &[&str] = &[
    "In PDD, prompts are the source. Code follows the prompts.",
    "1. Orient: run pdd status [--changed] for prompts, Stories, and verify paths.",
    "2. Prompt: prompts/NAME.prompt.md — plain English rules + ## Dependencies.",
    "3. Story & Test: user_stories/STORY.md (## Acceptance criteria) +",
    "   tests/STORY.json (or tests/runtime/ when native tests live in tests/).",
    "4. Check: run pdd lint, pdd lint --ai (recommended), then pdd test.",
    "5. Review: review each changed prompt in chat or GitHub PR review.",
    "6. Build & Prove: code from approved prompts, then run pdd prove.",
];

pub fn focused_command_help(key: &str) -> Option<&'static str> {
    match key {
        "setup" => Some("Usage: pdd setup [--yes] [--skills-dir PATH] [--skip-repo]\n\nRun the 6-step onboarding wizard: check prerequisites (git, Node >= 22.16, gh),\ncheck PDD Cloud access/waitlist, install /pdd & /autopilot skills, register\npdd mcp and pre-stage @promptdriven/runtime-client, detect coding agents &\naccounts, and offer repository setup in interactive Git worktrees.\nCI and non-interactive setup skip the repository offer.\n\nOptions:\n  --yes               Register previewed MCP tools without prompting.\n  --skills-dir PATH   Install the /pdd and /autopilot skills into one folder.\n  --skip-repo         Skip the repository offer.\n\nRun `pdd init` to set up repository instructions explicitly."),
        "uninstall" => Some("Usage: pdd uninstall [--yes] [--dry-run]\n\nCleanly remove PDD-managed skills, MCP server entries, managed runtime-client\ncache, the PDD state folder, and legacy shell blocks. Leaves your own ~/.claude\nand ~/.codex data untouched and prints how to uninstall the binary itself.\n\nOptions:\n  --yes       Remove listed items without prompting for confirmation.\n  --dry-run   List what would be removed without changing any files."),
        "request-access" => Some("Usage: pdd request-access [--accept-terms --use-case CASE | --status | --wait]\n\nJoin the PDD Cloud waitlist with your GitHub CLI login, check status, or wait\nfor manual review.\n\nOptions:\n  --status              Check current PDD Cloud access status.\n  --wait                Wait up to 10 minutes for pending review.\n  --accept-terms        Accept Terms of Service (required non-interactively).\n  --use-case CASE       One of: personal, business, research, enterprise."),
        "init" => Some("Usage: pdd init\n\nAdd or refresh Prompt Space first instructions in AGENTS.md and in\nCLAUDE.md when Claude Code is detected or CLAUDE.md exists. Report the\ndetected language and test command. Never edits root .gitignore.\n\nUse after `pdd setup` to set up repository instructions explicitly."),
        "doctor" => Some("Usage: pdd doctor [--json]\n\nRun a fast, read-only health check on this machine. Writes zero files.\n\nChecks:\n  • CLI version, engine, and Node.js >= 22.16.0 requirement\n  • Project pdd.json CLI version pin (cli_version / min_cli_version)\n  • Competing pdd installs, login-shell PATH parity, and legacy shell blocks\n  • Installed /pdd agent skills (stale, missing, or retired copies)\n  • Agent MCP configs (Codex, Claude Code, Gemini, Antigravity)\n  • GitHub CLI (gh) sign-in for live previews (advisory only)\n\nOptions:\n  --json   Print the pdd.doctor.v1 JSON report.\n\nExit codes:\n  0  Healthy (advisories may still be shown)\n  1  One or more actionable issues found"),
        "prove" => Some("Usage: pdd prove [options]\n\nVerify lint, diff hygiene, matched verify.paths user paths, and tests\nagainst your base branch (offline, 0 AI calls).\n\nCommon options:\n  --base REF         Compare against REF instead of main/master.\n  --focused          Always skip repo-wide verify.test; unmapped edits or\n                     unrun modified tests stay Not proved.\n  --require-clean    Fail closed (exit 3) when the worktree has uncommitted\n                     changes instead of warning on a dirty proof.\n  --timeout MIN      Hard per-step limit in whole minutes (1..120).\n  --verbose          Show formal status and proof-tier details.\n  --json             Print the pdd.prove.v1 JSON receipt.\n\nBug-fix proof (proves a test fails on base with TEXT and passes on head):\n  pdd prove --base main --test \"npm test\" --expect \"ERR_EMPTY\"\n  [--overlay GLOB] [--setup CMD] [--require-clean]\n\nExit codes:\n  0  Proved\n  1  Failed (lint, diff, or test failure)\n  2  Invalid options or outside a Git repository\n  3  Not proved (missing runner, capability, base ref, dirty or unmapped edit)"),
        "update" | "update --dry-run" => Some("Usage: pdd update [--dry-run]\n\nUpdate a user-owned npm, Volta, uv tool, or pipx install and refresh skills.\nWith --dry-run, show the Python upgrade command or check release availability\nwithout installing.\nTo run the latest main, build it from source with Rust:\n  cargo install --locked --git https://github.com/promptdriven/pdd \\\n    pdd-cli pdd-accounts"),
        "test" => Some("Usage: pdd test [STORY...] [options]\n\nEveryday commands:\n  pdd test [STORY...]                Run Stories on the interpreter (online)\n  pdd test --target code [STORY...]  Run CLI/HTTP/MCP Stories (offline)\n  pdd test --files [STORY...]        List exact upload files (offline)\n  pdd test --read [BATCH]            Read saved test results (online)\n  pdd test --screen URL --drawing P  Compare page vs .ui.svg (offline)\n\nCommon options:\n  --fresh          Skip local and server cache reuse.\n  --lf             Re-run only previously failed Stories.\n  --look           With --screen, check look (--full-page includes below fold).\n  --verbose        Show full step details and ungrouped skip reasons.\n  --json           Print structured JSON output.\n  --timeout MIN    Limit wait per Story (1..120 minutes).\n  --fail-fast      Stop immediately on maintenance (--maintenance-timeout SEC).\n\nExit codes:\n  0  Passed\n  1  Failed (or only some checks ran with --target code)\n  2  Invalid options, bad selection, or outside a Git repository\n  3  Unknown or still running. Run pdd test --read <batch> later.\n  4  Refused. Read the reason in the output.\n  5  Not run (for example, no Story could run or the browser is missing)\n  6  Screen door not ready\n\nMore modes (--retry, --affected, --journeys, --target both, --blind-build,\n--live-local, call budgets): run `pdd test --help --all`."),
        "." => Some("Usage: pdd [options] <PROMPT.md|STORY|.> [args...]\n\nRun prompts directly on the Prompt Interpreter (uses your gh sign-in):\n  pdd prompts/app.prompt.md [args...]  Run a prompt file directly\n  pdd STORY                            Open a Story session\n  pdd .                                Open the whole project\n\nCommon options:\n  --page           Open the browser Screen/Form page.\n  --cli            Run as a terminal CLI (--shell opens a shell).\n  --serve [PORT]   Serve HTTP requests on 127.0.0.1 (default 8080).\n  --fresh          Skip cached interpreter answers.\n  --new            Start a fresh session.\n  --max-calls N    Limit interpreter calls (1..1000, default 400).\n  --no-open        Do not open the browser automatically.\n  --stop [TARGET]  Stop an open session.\n\nMore (--product, --live-local, --data, --fail-fast, --maintenance-timeout):\nrun `pdd . --help --all`."),
        "vector export" => Some("Usage: pdd vector export [INPUT] [--out PATH] [--story PATH] [--entry PATH]\n      [--op OP] [--criterion ID] [--max-steps N] [--split] [--write] [--json]\n\nConvert formal test specs (pdd.formal-vectors.v1) or Quint ITF traces\ninto pdd lint-clean Short JSON companion vectors offline (dry-run default).\n\nOptions:\n  --out PATH         Preview label, or output base path with --write.\n                     Write within the repository or use an absolute temp path.\n  --story PATH       Override story_path on emitted scenarios.\n  --entry PATH       Select matching cases or set the entry for all cases.\n  --op OP            Default operation name for cases missing op.\n  --criterion ID     Default Story criterion ID (default: 1).\n  --max-steps N      Max steps per companion file (1..1000, default: 15).\n  --split            Chunk > --max-steps into -01/-02 files preserving $step.\n  --write            Write emitted Short JSON files to disk.\n  --json             Print pdd.formal-vectors-export.v1 JSON.\n\nInput schema (pdd.formal-vectors.v1):\n  Top-level: schema_version, entry_path?, story_path?, default_op?,\n    default_criterion?, initial_world?, simulation?, seeds?, cases[]\n  Each case: id?, op?, entry_path?, criterion?, input? | from?, patch?,\n    set?, error?, expect? ({\"/ptr\": val}), expect_world?, checks?\n  State chaining: put {\"$step\": \"prev-id#/field\"} inside input/patch/set.\n\nMinimal stateful example:\n  { \"schema_version\": \"pdd.formal-vectors.v1\",\n    \"entry_path\": \"prompts/app.prompt.md\", \"default_op\": \"put\",\n    \"initial_world\": { \"items\": {} },\n    \"cases\": [\n      { \"id\": \"c1\", \"input\": { \"k\": \"a\" }, \"expect\": { \"/id\": \"1\" } },\n      { \"id\": \"c2\", \"op\": \"get\",\n        \"input\": { \"id\": { \"$step\": \"c1#/id\" } },\n        \"expect\": { \"/k\": \"a\" } }\n    ] }"),
        _ => None,
    }
}
