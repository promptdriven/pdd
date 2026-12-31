# Local command catalog

Holds the single list of public `pdd` commands, options, help topics, and retired command words shared by argument parsing, help output, `docs/cli.md`, and shell completion.

When parsing, help, and tab completion each keep their own copy of the command list, flags drift out of sync and people see stale advice. Keeping one authoritative catalog guarantees that every valid command parses, documents itself, and completes the same way.

**In short**
- Starts when the CLI parses a command prefix, renders help text, checks whether a word was retired, or reads canonical command names.
- Limits: root help stays within 80 columns, everyday `pdd test --help` fits within 30 lines and 79 columns, and zero files are read from disk.
- When it says no: unknown prefixes return `unknown_command`, unknown help topics return `unknown_topic`, and retired words return exit-2 replacement guidance without running anything.

![Inputs, outputs and dependencies of cli/command-catalog](../../.pdd/cards/cli/command-catalog.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `find_route` | `{ prefix: text[] }` | [CliCommandSpec](../../contracts/cli.md#clicommandspec) | `unknown_command` | — |
| `public_help_text` | `{ topic?: text, prefix?: text[], show_all: bool }` | [HelpTopic](../../contracts/cli.md#helptopic) | `unknown_topic` | — |
| `removed_command_message` | `{ words: text[] }` | `{ removed: bool, message? }` | — | — |
| `command_names` | `{}` | `{ test: "test", lint: "lint", draw: "draw", prove: "prove", update: "update" }` | — | — |

## Shared state

- `command_catalog` — `r/w` — [CliCommandSpec](../../contracts/cli.md#clicommandspec)

## Dependencies

- [CliCommandSpec](../../contracts/cli.md#clicommandspec)
- [HelpTopic](../../contracts/cli.md#helptopic)
- [CliConfig](../../contracts/cli.md#cliconfig)

</details>

## One help and route lookup from start to end

Maya types `pdd --help` in her terminal. The catalog returns the root help view with the 4-step Quick start, the core commands (`pdd lint`, `pdd draw`, `pdd test`, `pdd <PROMPT.md|STORY|.>`, `pdd prove`, `pdd update`), the `Autopilot` pointer, and the footer naming `pdd help prompting` and `pdd help all`. Next she runs `pdd install herdr`, and `find_route` matches the two-word prefix `["install", "herdr"]` directly. When she mistypes `pdd statis`, the parser finds no matching route and stops with exit `2`.

## What the catalog covers

Every public route declares one stable `id`, exact word `prefix`, operand mode, option specs, and plain help forms. **Help output, argument parsing, and shell completion all read from this single catalog with zero duplicate tables.**

The catalog groups commands for the lean 10-crate CLI:

- Core workflow and setup: `setup` (`--yes`, `--agent`, `--prompt-space`, `--skills-dir`, `--skip-repo`, hidden `--update`), `init`, `doctor`, `uninstall` (`--yes`, `--dry-run`, `--verbose`, `--skills-dir`), `request-access` (`--status`, `--wait`, `--accept-terms`, `--use-case CASE`, `--email EMAIL`, `--json`), `telemetry` (`status`, `on`, `off`, each accepting `--json`, with bare `pdd telemetry [--json]` showing status), `install herdr`, `status` (`--files`, `--changed`, `--slices`, `--graph`, `--no-git`, `--from`, `--branch`, `--all`, `--check`, `--json`), `owner`, `lint` (`--ai`, `--contracts`, `--diff`, `--base`, `--no-git`, `--fail-on-warning`, `--max-warnings <N>`, `--json`, hidden `--remote`, `--scenario-only` (boolean flag requiring `--remote` and explicit scenario or Story target(s), never directories), and `--metrics`), `draw` (`--check`, `--theme auto|light|dark`, `--out-dir`, `--verbose`, `--json`), `test` (`--mock`, `--target code|both`, `--blind-build`, `--jit`, `--no-jit`, `--offline`, `--step STEP_ID` (repeatable diagnostic subset selector), `--scenario-only` (boolean flag running explicit scenario or Story target(s), never directories, without requiring sibling coverage or certifying a full Story pass), `--affected` with optional `--base REF`, `--journeys`, `--lf`, `--cache-clear` and `--fresh` (the same for checks, and both refused with `--lf`), `--read`, `--retry`, `--reconcile`, `--reconcile-stale`, `--files`, `--screen`/`--drawing`/`--look`/`--full-page`, `--timeout <1..120>`, `--json`; hidden `--retry-unresolved` fails closed with exit `2` guidance), direct `.prompt.md`, Story, `.`, or bare `pdd` execution (resolving root `pdd.json` `"entry"` when set, with `--mock` for simulated-only runs, `--serve [PORT]` (with optional `--auto-rollover`, `--host-mode mcp-app|web|embed`, and `--surfaces CSV`) serving HTTP routes, managed multi-surface previews, or plain-prose UI screens (`render` / `handle_event`) on `127.0.0.1`, accepting `0..65535` where `0` picks an ephemeral port and omission defaults to `8080`, `--max-calls <1..10000>` across Try modes (`--serve`, `--cli`, `--page`, `--call`, and bare direct runs; Check and `lint --remote` keep `1..1000`), `--call <operation>` invoking one prompt operation headlessly with `--input JSON`, `--input-file PATH`, `--stdin`, `--prompt REL_PATH`, `--fresh`, `--new`, `--max-calls N`, `--json`, and `--quiet` / `-q`, and without retired `--agent`, `--app-map`, `--live-local`, or `--verbose` flags), `prove` (`--mock`, `--dangerously-skip-permissions`, `--real <need>`, `--sandbox os|vm`, `--agent-sandbox`, `--check-mutations`), `audit` (`--blind`, `--dry-run`, `--export-bundle PATH`, `--base REF`, `--include-stories`, `--endpoint URL`, `--mcp-url URL`, `--cli-bin PATH`, `--inject-canaries`, `--canary VALUE`, `--cold-start-sla-ms MS`, `--require-repro`, `--repro-dir PATH`, `--promote-repros`, `--provider NAME`, `--model M`, `--effort E`, `--timeout MIN`, `--receipt-out PATH`, `--json`), `connect` (`--must-match REGEX`, `--scoped-token`, `--separate-login`), `auto-approve` (`on --owner <owner>`, `off`), `approvals` (`--approve`, `--json`), `vector export`, `update`, `jobs`, `mcp`, `completion bash|zsh`, `help` (including `help prompting` and `help all`), and `--version` / `-V` / `-VV`.
- Autopilot and throughput: `pdd autopilot` is a lean offline pointer directing people to the `/autopilot` agent skill, `pdd install herdr` for unattended multi-issue runs, and `pdd metrics` for issue and PR throughput. `pdd install herdr` and `pdd metrics` are first-class routes in the catalog.
- Opt-in Client JIT: `jit status`, `jit compile` (supporting invocation-scoped `--model`, `--effort`, and opt-in `--strict-compiler` alongside `--operation`, `--force`, and `--provider`), and `jit invalidate`, shown under `Advanced & plumbing` in `pdd help all` (the JIT routes require `Node.js >= 22.16.0`).
- Cloud accounts, billing, and agent wrappers: `codex`, `claude`, `agy` (intercepting leading `--account`, `--pdd-help`, and `--agent-sandbox` before forwarding the remaining argument tail), `billing` (optional `status`, plus `history`, `packs`, `claim-starter`, `buy`, `receipt`, `auto-reload` [`status`, `setup`, `set`, `remove-card`], and `reserve`; supporting `--json` everywhere and strictly human-gated Stripe Checkout links), and `accounts` (optional bare `LABEL` or `info`, plus `list`, `show`, `status`, `whoami`, `current`, `why`, `add`, `import`, `use`, `next`, `policy`, `reset`, `pause`, `unpause`, `interpreter`, `share`, `accept`, `unshare`, `leave`, `remove`, `log`; overview accepts `--fresh`, `--verify`, `--provider`, `--active`, `--json`).
- Account live verification uses `--fresh` (with quiet legacy alias `--verify`) on the overview (`pdd accounts`, `pdd accounts list`) and single-seat inspection (`pdd accounts <LABEL>`, `pdd accounts info <LABEL>`, `pdd accounts show <LABEL>`). Other account subcommands such as `status` refuse `--fresh` and `--verify` with exit `2`.
- Quiet aliases: `-V` parses identically to `--version` and `upgrade` parses identically to `update`, while staying omitted from shell completion.

Autopilot help describes native subagents by default and Herdr Mission-Control inside a live Herdr session. `pdd autopilot` accepts `--json` and routes the `check-policy`, `verify-receipt`, `ship-check`, and `preflight` commands.

Help for `pdd draw` names `.pdd/cards/` as the default card destination and explains that write mode updates the prompt's image link. Help for `pdd init` names the generated-card attributes for `.pdd/cards/**` and `*.prompt.svg`.

`pdd update --dry-run` previews CLI and managed runtime-client releases. The `--json` flag selects the same read-only check with JSON output and can appear with or without `--dry-run`. The parser rejects `pdd update --check` and `pdd upgrade --check` with exit `2`.

User-facing help always names the hosted service the `Prompt Interpreter` (or "PDD interpreter").

Full help shows `pdd test [PATH|STORY...] [--mock] [--command-manifest PATH] [--real NEED] [--sandbox os|vm] [--agent-sandbox]`, `pdd <STORY|.> [--mock] [--command-manifest PATH] [--real NEED] [--sandbox os|vm] [--agent-sandbox]`, `pdd connect <need> [--must-match REGEX] [--scoped-token|--separate-login]`, `pdd auto-approve on --owner <owner>`, `pdd auto-approve off`, and `pdd approvals [--approve]` with their compatible options. Describe the manifest as an optional restriction, local proof as sandboxed by default when `pdd.json` declares local needs (OS, native Windows, VM, or `--agent-sandbox`), `--mock` as simulated-only opt-in, and `pdd doctor` as the local readiness checklist. `pdd prove` help names automatic local proof, `--mock`, `--dangerously-skip-permissions`, `--real <need>`, `--sandbox <os|vm>`, `--agent-sandbox`, `--check-mutations`, and exit `3` for `Not proved`. Keep existing help length limits and completion behavior.

## Catalog lookups

`pdd test --no-open` disables opening the billing page automatically. Both focused and full test help list this option. `--no-repo-metadata` on `pdd test` and direct `pdd <PROMPT.md|STORY|.>` (including `--call` and bare `pdd` with `pdd.json` `"entry"`) suppresses `X-PDD-Repo-Slug` and `X-PDD-Project-Id` headers on hosted requests.

### `find_route`

Matches a command prefix to its catalog route specification. **The longest exact prefix wins before falling back to direct execution or refusal.**

It says no when:

- no public route matches the given prefix → `unknown_command`

For example: `["install", "herdr"]` matches the `install herdr` route, while `["statis"]` returns `unknown_command`.

### `public_help_text`

Builds the structured help view for root help, focused command help, `help all`, or the `prompting` topic without reading files on disk. **Root help stays scannable within 80 columns and never dumps raw local install paths.**

- Root help (`topic: "default"`) shows the heading, usage line, 4-step Quick start (`pdd setup`, `pdd doctor`, `pdd init`, `/pdd <task>`), everyday groups (`pdd lint`, `pdd draw`, `pdd test`, `pdd <PROMPT.md|STORY|.>`, `pdd prove`, `pdd update`, noting that bare `pdd` launches `"entry"` from `pdd.json` when set, `Autopilot` pointing to `/autopilot`, `pdd install herdr`, and `pdd metrics`, `Cloud accounts`, and `Help`), and a footer naming `pdd help prompting` and `pdd help all`.
- `pdd help all` (`show_all: true`) adds `Advanced & plumbing` (`mcp`, `jobs`, `jit`, `completion`, `-VV`).
- Focused help for `pdd status` lists `pdd status`, `pdd status --files`, `pdd status --changed`, and `pdd status --slices [--json]` (printing topological parallel slice waves, exclusive `Owns` paths, and rollup commands from `product/plan.md ## Runs`). Focused help for `pdd owner` describes ownership through top-of-file owner lines.
- `pdd help prompting` teaches the 6-step loop (`prompts/NAME.prompt.md`, `## Dependencies`, `user_stories/STORY.md`, `Acceptance criteria`, `tests/STORY.json`, `pdd lint`, `pdd lint --ai`, `pdd test`, `pdd <PROMPT.md|STORY|.>`, `pdd prove`) and substitutes `PACKAGE_ROOT` into full paths for `skills/pdd/SKILL.md` and `skills/pdd/references/prompting.md`. It shows the named criterion `**done-task**` and its matching `"done-task"` check group.
- Focused setup help says that `--yes` writes the Prompt Space notes for detected agents at any access status and that `--prompt-space` reapplies those notes. It names `Setup complete.` and explains that `Setup incomplete:` gives the remaining work or reason.
- Focused command help keeps every focused page within `79` columns and keeps everyday `pdd test --help` within `30` lines and `79` columns, showing `pdd test [STORY...]`, `pdd test --target code`, `pdd test --files`, `pdd test --read`, `pdd test --screen`, `--step ID` (diagnostic subset, not a full Story pass), `--details`, an `Examples:` section with `pdd test place-order --fresh`, `Prompt Interpreter`, exit codes `0–6`, and a pointer to `pdd test --help --all` (which lists the repeatable `--step STEP_ID` diagnostic form, lists `--single-request` alongside `--max-total-calls N` and `--no-restart-replacement`, the boolean `--scenario-only` flag for explicit scenario or Story target(s) (never directories) without certifying a full Story pass, and states that when `--max-calls` is omitted, default call caps are owned by the interpreter service while explicit `--max-calls` overrides the cap within `1` to `1000`). Focused help also covers `metrics` (`Usage: pdd metrics` with an `Options:` section documenting its flags and day-boundary/timezone defaults including `9am-9am PT` via `WORKFLOW.md`, `--tz`, and `--day-start`), `jit` (`jit status`, `jit compile`, `jit invalidate`), `completion`, `vector`, `accounts` (with everyday `pdd accounts --help` grouped into four plain-English sections — `See Your Seats`, `Add & Launch`, `Control Seats`, and `Share With Your Team` — showing `--fresh`, `<LABEL>`, `--provider`, `--active`, and `pdd accounts leave LABEL` right below `accept` without requiring `--all`), and every `accounts` subcommand (`list`, `info`, `show`, `import`, `next`, `reset`, `pause`, `unpause`, `accept`, `unshare`, `leave` with `Usage: pdd accounts leave LABEL` describing leaving a `direct or org/team` shared seat without affecting the owner, `remove` with `Usage: pdd accounts remove LABEL` stating it deletes an owned seat and directing shared-seat users to `pdd accounts leave LABEL`, `log`), alongside `update`/`upgrade` (`pdd update` and `cargo install --locked --git https://github.com/promptdriven/pdd`), `status` (`pdd status [PATH...]`, `--files`, `--slices`, `--changed`, `pdd status --graph [--no-git]`), `lint` (`pdd lint [TARGET...]`, `--fix`, `--no-fix`, `pdd lint --ai`, `--fail-on-warning`, `--max-warnings <N>`, and `pdd lint --remote` with optional `--scenario-only` for explicit scenario or Story targets on `Prompt Interpreter` with `0 AI calls` under `--all`), `draw` (`Usage: pdd draw`, `--check`, `--verbose`), `request-access` (`Usage: pdd request-access`, `--status`, `--wait`, `--accept-terms`, `--use-case CASE`, `--email EMAIL`, `--json`), `telemetry` (`Usage: pdd telemetry [status|on|off] [--json]`, naming `~/.pdd/telemetry.json`, `PDD_TELEMETRY`, and the 1-line privacy summary), `billing` (`Usage: pdd billing [status|history|packs|claim-starter|buy|receipt|auto-reload|reserve] [--json]`, showing everyday credit-check, pack, receipt, safe Stripe Checkout handoff, auto-reload, and seat reserve forms), `uninstall` (`--verbose`), `prove` (`Usage: pdd prove`, `--base REF`, `--isolated`, and `pdd prove contrast`), and `.` direct execution (within `22` lines and `79` columns, showing `pdd [options] <PROMPT.md|STORY|.> [args...]`, bare `pdd` resolving `pdd.json` `"entry"`, `Prompt Interpreter`, `gh sign-in`, `--serve [PORT]`, `--call OP` without repeating `--call` in the footer, `--no-wait` noting `--interactive`/`--wait` to wait, and the `pdd prompts/app.prompt.md -- --help` passthrough example, listing `--fresh`, `--data FILE`, `--show-data`, and `-q`/`--quiet` as direct CLI prefix options alongside prefix `--interactive`/`--wait` before a `.prompt.md` file or on a Story/`.`, with full `--call` and managed-preview `--serve` flags (`--host-mode mcp-app|web|embed`, `--surfaces CSV`) under `pdd . --help --all`).

It says no when:

- `topic` or `prefix` does not match any catalog topic or route → `unknown_topic`

For example: asking for `topic: "prompting"` returns the 6-step guide with `PACKAGE_ROOT` substituted, while asking for `prefix: ["test"]` with `show_all: false` returns the compact 30-line `pdd test --help` view.

### `removed_command_message`

Checks whether a command word or prefix was retired and returns a one-line replacement hint. **Retired commands are rejected both at top level and right after `help` so they never execute or display help.**

Retired prefixes include `lint --graph`, `workflow`, `approve`, `graph`, `autopilot graph`, `contracts`, `product`, `product contracts`, `files`, `accounts codex` (pointing to `pdd codex`), `accounts sync` (pointing to `pdd codex`, `pdd claude`, `pdd agy`, or `pdd accounts`), and `accounts auto` (pointing to `pdd codex` / `pdd claude` and `pdd uninstall`). Each returns `{ removed: true, message }` pointing to the current command; active or unknown prefixes (including `check`, `try`, `sim`, `simulate`, and `run`) return `{ removed: false }`. Specifically, `lint` (or `help lint`) with `--graph` anywhere before `--` — regardless of other flags such as `--no-git`, `--fix`, or `--no-fix` — returns `{ removed: true, message: "pdd lint --graph was removed. Run pdd status --graph instead." }`.

For example: passing `["help", "workflow"]` returns `{ removed: true, message }` pointing to `/pdd`, `pdd prove`, and `/autopilot`, instead of printing help for a removed word, while passing `["check"]` or `["try"]` returns `{ removed: false }`.

### `command_names`

Returns the canonical everyday verb map `{ test: "test", lint: "lint", draw: "draw", prove: "prove", update: "update" }` used by help, diagnostics, and completion. **All user-facing diagnostics pull their core verb names from this single map so wording never drifts.**

The longest route prefix routes `prove contrast` to contrast-specific flags and help before the `prove` branch-verification route. Branch help describes merge-base configuration as the default (`--trust-base`) and requires `--trust-worktree` for working-tree configuration or a custom focused command. The branch route retains the legacy contrast flags for the compatibility form.

**Full test help lists `--base REF` on both affected test forms** (`pdd test --affected` and `pdd test --affected --files`), lists `pdd test --stale [--files] [--target code|both] [PATH|STORY...] [--json]` on the `test` route, and documents all four slice planner modes (`serial/split/slices/invalid`) under `pdd status --help`.
