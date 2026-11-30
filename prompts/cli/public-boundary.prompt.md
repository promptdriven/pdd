# Local PDD command boundary

Defines the public `pdd` command surface, local-first execution rules, user-facing wording, and packaging boundaries for the authoring kit. Keeps discovery and offline checks free of private dependencies while making hosted-service access explicit.

## Dependencies

- [Stateless proof](prove.prompt.md): `pdd prove` offline merge-base and isolated base-vs-head bug-contrast proofs with zero interpreter calls.
- [Codex readability and quality lint](codex-lint.prompt.md): `pdd lint --codex` read-only checks.
- [Prompting guide](../../skills/pdd/references/prompting.md): authoring standard.

## Domain decisions

### Public command surface and exit policy

- Keep `pdd` as the command name and ship one `/pdd` skill (`$pdd` in Codex, `/pdd` in Claude Code) alongside local CLI commands.
- Local surface: help (root help, known local command help, `help prompting`), `--version` (`-V`), `-VV`, `completion bash|zsh`, `setup`, `init`, `status`, `lint`, `prove`, `files`, `owner`, `update`, `contracts`, `jobs`, `mcp`, `upgrade`, `accounts`, `product`, `graph`, `autopilot`.
- No `session` or `pdd workflow` command: people open Codex, Claude Code, Gemini CLI, or Antigravity and invoke `/pdd` (`$pdd`), use `pdd prove` for base-vs-head proof, or run `pdd autopilot` for headless background issue runs.
- Keep one catalog authoritative for help, parser, and completion; parse before local reads; refuse unknown, excluded, or removed commands (including with help flags) before effects; never echo untrusted input.
- Local discovery reads never create project files; [project setup](project-setup.prompt.md) (`pdd init`) writes its 4-line instruction block on request. On explicit consent (`--yes` or interactive `y/N`), [agent MCP setup](agent-mcp-setup.prompt.md) registers only the previewed PDD Prompt Interpreter MCP server entry in detected user configs.

| Exit | Meaning |
|---|---|
| `0` | Success |
| `2` | Unsupported syntax, or unknown/excluded/removed command |
| `1` | Local filesystem or check failure |

### Packaging and vendored dependencies

- Package metadata/lock depend only on bundled `@promptdriven/runtime-client`, keep bin `pdd`, ship complete docs/skills/example assets, and avoid lifecycle scripts.
- May include a licensed, attributed vendored public TOML parser under `src/vendor/` for safe config validation with no `npm install` or registry access at runtime.

### PDD interpreter

- The PDD interpreter is the hosted service that checks and runs prompts. User-facing lines call it `"the PDD interpreter"` (then `"the interpreter"`). Forbidden in user-facing lines: `"PDD runtime"` or `"the runtime"`.
- Machine-read names keep `"runtime"`: schema IDs `prompt-runtime.*`, `DEFAULT_RUNTIME_URL`, `PDD_RUNTIME_URL`, `~/.pdd/runtime`, `runtime-capture-v1`, local dispositions `runtime-check` and `runtime-try`, `Runtime interface` labels, and verbatim server messages.
- Summary line: `Prompt tests (<story>): …` ([Prompt tests words](prompt-tests-words.prompt.md)).

| Command group | Hosted access | Token and network rules |
|---|---|---|
| `pdd test`, `pdd lint --remote`, direct `pdd <PROMPT.md|STORY|.>`, Try tools in `pdd mcp` | PDD interpreter via [Runtime seam](runtime-seam.prompt.md) | User's `gh` token stays in memory; never in files, logs, argv, URLs, or errors |
| `pdd -VV` | [Detailed version](interpreter-version.prompt.md) | Bounded metadata-only `GET`, zero AI calls |
| `pdd accounts` | [Cloud accounts CLI](accounts-cli.prompt.md), [Cloud accounts and login pool](login-pool.prompt.md) | PDD Cloud Accounts endpoints only |
| All other commands | None | Strictly local; zero hosted calls |

### Command words

- User-facing lines use [Names](command-catalog.prompt.md#names) (`pdd test`, `pdd lint`) and direct execution (`pdd <PROMPT.md|STORY|.>`). Wrapper errors for `--cli` or `--serve` start with `pdd:`.
- Forbidden in user-facing lines: `pdd check`, `pdd try`, `pdd try:`, `pdd sim`, `pdd simulate`. Only [removal lines](argument-parser.prompt.md#removed-names) name removed commands.
- Machine-read names keep `check`/`try` where servers, files, and scripts rely on them: wire commands `check` and `try`, `/v1/try/…`, `.pdd/try`, `PDD Try launcher v1`, `x-pdd-try-*` headers, `tries/` records, local dispositions `runtime-check` and `runtime-try`.

## Operations

Policy contract enforced across `bin/pdd.mjs`, `src/command-catalog.mjs`, `src/argument-parser.mjs`, `src/completion.mjs`, and `src/pdd-cli.mjs` (exports no runtime symbols).

## Caller and installer navigation

- `pdd` pastes no guide or skill text: help names installed `skills/pdd/SKILL.md` and `skills/pdd/references/prompting.md` and gives a short summary ([Learn PDD](command-catalog.prompt.md#learn-pdd)); the agent loads them on demand.
- Ships one visible skill `skills/pdd/` and retires split skills (`pdd-autopilot`, `pdd-check`, `pdd-merge`, `pdd-setup`, `pdd-prompting`, `pdd-small-change`, `pdd-bug`, `pdd-feature`, `pdd-product`, `pdd-graph`).
- `pdd setup` installs missing skills via [skills install](skills-install.prompt.md), respecting Claude Code plugin installs while cleaning marked retired split skills, or targeting `--skills-dir`.
- Normal CLI commands refresh existing `.pdd-skill.json`-marked user skill folders once per CLI version without touching unmarked folders or symlinks; `pdd upgrade [--main]` ([CLI upgrade](cli-upgrade.prompt.md)) updates a user-owned global npm or Volta `@promptdriven/pdd` install and refreshes marked skills.
- Writes skills only to user skill folders (`~/.agents/skills/`, existing marker-owned `~/.codex/skills/` or `$CODEX_HOME/skills/`, `~/.claude/skills/` or `$CLAUDE_CONFIG_DIR/skills/`, `~/.gemini/config/skills/`, or explicit `--skills-dir`), never to the person's repo.
