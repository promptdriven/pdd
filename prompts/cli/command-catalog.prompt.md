# Local command catalog

Own `src/command-catalog.mjs`; export `PUBLIC_COMMAND_ROUTES`, `PUBLIC_COMMAND_IDS`, `PUBLIC_COMMAND_MANIFEST`, `REMOVED_COMMANDS`, `NAMES` ([Names](#names)), `PUBLIC_HELP_TEXT` ([Help text](#help-text)), and `BUNDLED_WORKFLOW_NAMES` (`feature`, `bug`, `small-change`, `product`).

Each route has a stable `id`, exact `prefix`, `local` disposition, operand/option specs, and plain help forms. Expose no excluded command, private schema/type, service flag, or removed `pdd workflow` / `pdd approve` / `pdd dependencies` / `pdd graph` / `pdd contracts` / `pdd files` route. Help, parser, and shell completion share this one authority.

## Authoring

Read the full [Prompting guide](../../skills/pdd/references/prompting.md) before authoring prompts or Stories. Follow the [public boundary](public-boundary.prompt.md) for native authoring/generation scope and shared local command policy.

## Names

`NAMES` is the one place for the words of core commands: `{test: 'test', lint: 'lint', run: 'run'}`. Help forms and completion derive `test` and `lint` from `NAMES`, and `runJobs` derives the Try job label from `NAMES.run`.

| Route id | Prefix | Local | Quiet words | Removed words |
|---|---|---|---|---|
| `check` | `test` | `runtime-check` | | `check` (new command `pdd test`) |
| `lint` | `lint` | `lint` | | `check` with `--lint` (new command `pdd lint`) |
| `try` | *(empty — direct execution)* | `runtime-try` | | `simulate`, `sim`, `try` (in `REMOVED_COMMANDS`: `Run pdd <PROMPT.md|STORY> instead.`) |

- A quiet word (`-V` or the hidden `upgrade` alias for `update`) parses like the prefix of its route, with nothing added. Completion never offers it.
- A removed word runs nothing. The [argument parser](argument-parser.prompt.md#removed-names) refuses route-owned removed words (`check`, `check --lint`) and standalone `REMOVED_COMMANDS` (`simulate`, `sim`, `try` → `Run pdd <PROMPT.md|STORY> instead.`, `workflow` → actionable pointer to `/pdd`, `pdd prove`, and `pdd autopilot`, `approve` → actionable pointer to review and approve prompt changes in chat or GitHub PR review, `graph` / `autopilot graph` → actionable pointer to `pdd autopilot cluster` or GitHub native issue dependencies, `contracts` / `product contracts` → actionable pointer to link `contracts/*.md` under `## Dependencies` and run `pdd lint`, `files` → `Run pdd status --files instead.`, and `accounts auto on` → actionable pointer to `pdd-codex` and `pdd-claude`) with exit 2 and zero side effects.

## Core PDD workflow routes

- `setup` (`setup`, local `setup`): optional flags `--yes` (MCP consent only) and `--skip-repo` (skip the repository offer), hidden internal flag `--update` (used by `pdd update` to sync skills and refresh already-registered stale MCP entries silently), and text `--skills-dir`. Form: `pdd setup [--yes] [--skills-dir PATH] [--skip-repo]`. Help describes the interactive Git repository preview and default-yes confirmation, the opt-out, and the non-interactive and CI guard.
- `init` (`init`, local `init`): no operands or options. Form: `pdd init`. Help describes adding or refreshing the Prompt Space first instructions explicitly, including as a follow-up to machine setup.
- `status` (`status`, local `status`, [repo status](status.prompt.md)): optional repeated text `path`, options `--files` (flag), `--changed` (flag), `--from` (text), `--branch` (flag), `--all` (flag), `--check` (flag), and `--json` (flag). Forms: `pdd status [PATH...] [--json]`, `pdd status --files [--all] [--json]`, and `pdd status --changed [PATH...] [--from RANGE] [--branch] [--all] [--check] [--json]`.
- `check` (`test`, local `runtime-check`): optional repeated text `story`, options `--target` (`code`, `both`), hidden `--ports` (`sim`, `simulated`, `real`), `--affected`, `--journeys`, `--lf`, `--cache-clear`, `--fresh`, `--json`, `--verbose`, `--details`, `--timeout` (`1..120`), `--batch-timeout` (`1..1440`), `--maintenance-timeout` (`0..86400`), `--fail-fast`, `--max-calls` (`1..1000`), `--max-total-calls` (`1..999999`), `--no-restart-replacement`, `--live-local`, `--command-manifest`, `--allow-live-writes`, `--read`, `--retry`, `--retry-unresolved`, `--reconcile` (`uuid-or-batch`), `--reconcile-stale`, `--explain-bindings`, `--files`, `--app-map`, `--screen`, `--drawing`, `--look`, `--full-page`, `--blind-build`, `--builds` (`1..2`), `--agent`, `--resume`, `--jit`, `--no-jit`, `--offline`, and hidden `--bind-criteria` and `--request` (no hidden legacy lint flags on the `test` route).
  - Everyday `pdd test --help` fits within 30 lines and 79 columns, starting with `pdd test [STORY...]` followed by the 5 everyday forms (`pdd test`, `--target code`, `--files`, `--read`, `--screen`), online vs offline notes, common options including `--verbose`, `--fail-fast`, and `--maintenance-timeout`, vertical exit codes `0–6`, and a pointer to `pdd test --help --all` for advanced modes (`--retry`, `--affected`, `--journeys`, `--target both`, `--blind-build`, `--live-local`, `--bind-criteria`, `--full-page`, call budgets). Forms do not advertise `--ports real`.
  - Use the [runtime exit code table](runtime-exit.prompt.md#exit-code-table) for interpreter outcomes in `pdd test --help`. For exit 3, tell the user to read the saved result later with `pdd test --read`.
- `lint` (`lint`, local `lint`, implies `--lint`): optional repeated text `target`, public options `--ai`, `--provider` (`text` with completion choices `auto|codex|claude|gemini|pdd-codex|pdd-claude`), `--json`, `--diff` (`optional-text`), `--base` (`text`), `--no-git`, `--graph`, `--timeout` (`1..120`), `--maintenance-timeout` (`0..86400`), `--fail-fast`, plus hidden options `--metrics` (Rust only, flag for opt-in JSON prompt sizes), `--agent` (`text`, alias of `--provider`), `--model`, `--ai-emit-pack`, `--ai-emit-verify`, `--ai-apply`, `--local` (deprecated compatibility alias of plain offline `pdd lint` that writes a stderr notice), `--remote`, `--verbose`, and `--max-calls` (`1..1000`).
  - Exposes 3 clean public forms (`pdd lint [TARGET...] [--diff [BASE]] [--base REF] [--no-git] [--json]`, `pdd lint --ai [TARGET...] [--diff [BASE]] [--base REF] [--provider NAME] [--json] [--timeout MIN]`, and `pdd lint --graph [--no-git]`) describing offline file checks with local runtime preflight, **recommended** advisory AI review (exit `0` on AI warnings; exit `1` only on offline errors), and the repository's architecture graph (`pdd.arch-graph.v1` JSON, #3895), plus `hiddenForms` revealing `pdd lint --remote [TARGET...] [--json] [--timeout MIN] [--maintenance-timeout SEC] [--fail-fast] [--max-calls N]` under `pdd lint --help --all`.
- `vector.export` (`vector export`, local `vector-export`): optional text operand `input`, options `--out` (text), `--story` (text), `--entry` (text), `--op` (text), `--criterion` (text), `--max-steps` (`integer` `1..1000`), `--split` (flag), `--write` (flag), `--json` (flag). Form: `pdd vector export [INPUT] [--out PATH] [--story PATH] [--entry PATH] [--op OP] [--criterion ID] [--max-steps N] [--split] [--write] [--json]`. Converts formal test specs (`pdd.formal-vectors.v1`) or Quint ITF traces into `pdd lint`-clean Short JSON companion vectors offline (dry-run by default; writes files only with `--write`). Surfaced in root `pdd --help` under `Core PDD workflow` and provides focused `pdd vector export --help` documenting the `pdd.formal-vectors.v1` schema and minimal stateful `$step` example.
- `prove` (`prove`, local `prove`): no operands, options `--base`, `--focused`, `--require-clean`, `--verbose`, `--test`, `--expect`, `--overlay`, `--setup`, `--timeout` (`1..120`), `--json`. Forms cover zero-flag merge-base proof (`pdd prove [--base REF] [--focused] [--require-clean] [--timeout MIN] [--verbose] [--json]`) and isolated base-vs-head bug-contrast proof (`pdd prove --base REF --test CMD --expect TEXT [--overlay GLOB] [--setup CMD] [--require-clean] [--timeout MIN] [--json]`).
- `try` (empty prefix — direct Prompt Interpreter execution, local `runtime-try`): optional text `target` (`.prompt.md` / `app-map.json` with optional verbatim program args, a Story selector, or `.` for whole-project mode), options `--product`, `--parts`, `--journey`, `--agent`, `--tab` (`call|screen|terminal|world`), `--new`, `--fresh`, `--live-local`, `--command-manifest`, `--allow-live-writes`, `--page`, `--cli`, `--shell`, `--save-last`, `--serve` (`optional-integer` `1..65535`, default `8080`), `--allow-origins` (text), `--trust-proxy` (flag), `--serve-token` (text), `--serve-header` (text), `--max-calls` (`1..1000`), `--maintenance-timeout` (`0..86400`), `--fail-fast`, `--no-open`, `--stop`, `--app-map`, `--no-wait`, `--data`, `--show-data`, `--verbose`, `--quiet`, `-q`. Forms cover direct execution (`pdd [OPTIONS] <PROMPT.md|STORY|.> [ARGS...]`, separating direct CLI prefix options `--fresh`, `--data FILE`, `--show-data`, `-q`/`--quiet`, and `--no-open` from interactive session options used without trailing program args), foreground owner-local command Story runs (`pdd <STORY|.> --live-local --command-manifest PATH [--allow-live-writes] [--new] [--max-calls N] [--tab call|screen|terminal|world] [--no-open]`), explicit `--page`, `--cli [--shell]`, `--serve [PORT] [--allow-origins CSV] [--trust-proxy] [--serve-token TOKEN] [--serve-header NAME]`, `--product`, `--save-last [STORY]`, and `--stop [STORY|PROMPT.md]`).
- `owner` (`owner`, local `file-owner`, [file owner lookup](file-owner.prompt.md)): required repeated text `path`, flag `--json`. Form `pdd owner <file...> [--json]` with plain-English description mentioning `// Prompt:` headers.
- `jobs` (`jobs`, local `runtime-jobs`): no operands or options. Form `pdd jobs`.
- `mcp` (`mcp`, local `mcp`): no operands or options. Form `pdd mcp`.
- `update` (`update`, local `update`, quiet alias `upgrade`): hidden flag `--main` (it only prints the cargo build hint). Form `pdd update`. Explain that release updates use npm.
- `doctor` (`doctor`, local `doctor`): flag `--json`. Form `pdd doctor [--json]`. Read-only host health check for Node, competing `pdd` installs, login-shell `PATH` parity, agent skills, MCP configs, and `gh` sign-in.

## Client JIT routes

Opt-in Client JIT runs prompt operations locally through the Node.js 22+ host. [Client JIT CLI bridge](client-jit-cli.prompt.md) owns behavior; no other route needs Node.

- `jit.status` (`jit status`, local `jit`): flag `--json`. Form: `pdd jit status [--json]`. Shows the JIT thermometer: percent compiled, cached artifacts, invalidated artifacts and AI calls saved.
- `jit.compile` (`jit compile`, local `jit`): optional text operand `prompt`, options `--operation` (text), `--force` (flag), `--provider` (text with completion choices `codex|claude|pdd-codex|pdd-claude`), `--json` (flag). Form: `pdd jit compile [PROMPT] [--operation OP] [--force] [--provider NAME] [--json]`.
- `jit.invalidate` (`jit invalidate`, local `jit`): optional text operand `prompt`, flags `--all` and `--json`. Form: `pdd jit invalidate [PROMPT] [--all] [--json]`.
- `pdd jit` alone prints the focused help of the three routes, like `pdd product`.
- `check` (`test`) adds flags `--jit`, `--no-jit` and `--offline` with form `pdd test --jit [STORY...] [--offline] [--json]` (opt-in Client JIT Check: hosted interpreter plus local artifacts, or local only with `--offline`) and the note that `--no-jit` forces the ordinary hosted Check, which is also the default.
- Root help lists `pdd jit status|compile|invalidate` under `Advanced & plumbing` only.

## Cloud accounts routes

- `codex`, `claude`, and `agy` are exact top-level prefixes with local disposition `tool`, optional repeated text arguments and no PDD catalog options. Each publishes `pdd TOOL [ARGS...]` in root and full help under Cloud accounts, as the primary form. `agy` also publishes `pdd agy --account LABEL [AGY_ARGS...]` (noting `--account` must precede Antigravity flags such as `--conversation`), and `pdd accounts --help` surfaces explicit Antigravity selection (`pdd agy --account LABEL [AGY_ARGS...]`) alongside `accounts` commands and in `accounts use` help (`pdd accounts use LABEL [--provider codex|claude|agy]`) so both persistent default pinning and single-session pinning are discoverable before a Cloud lookup. Route the entire argument tail to its wrapper. The existing `accounts codex` PTY route keeps its own help and separator behavior.

Catalog local disposition `accounts` ([Cloud accounts CLI](accounts-cli.prompt.md)): `accounts` and `accounts.list` (both accept `--json`), `accounts.show`, `accounts.status`, `accounts.add`, `accounts.import`, `accounts.use`, `accounts.next`, `accounts.reset`, `accounts.codex` (`passthrough: true`), `accounts.sync` (hidden `--print-codex-home`), `accounts.auto` (`off|status` only; `on` is refused via `REMOVED_COMMANDS`), `accounts.pause`, `accounts.unpause`, `accounts.interpreter`, `accounts.share`, `accounts.accept`, `accounts.unshare`, `accounts.leave`, `accounts.remove`, and `accounts.log`.
The `accounts.interpreter` route takes required `on|off` and `LABEL` operands, optional `--provider codex`, and `--json`. Include the route in the Cloud accounts group in root help. Publish `pdd accounts interpreter on|off LABEL [--provider codex] [--json]`.
The `accounts.add` and `accounts.import` routes accept optional `--no-interpreter` (Codex-only opt-out from the default-on Prompt Interpreter setting).
Register `accounts.show` with a required text `label` operand and publish `pdd accounts show LABEL [--provider codex|claude|agy] [--json]`. Describe account metadata and the owner's sign-in email in accounts help and mention `show` in the root Cloud accounts group.
Allow `agy` as an explicit provider for sharing, unsharing, leaving, removing, and viewing the audit log. These routes reuse the existing Cloud Accounts authorization and lease revocation behavior.

## Product routes

- `product.status` (`product status`, local `product-status`, `--json`, `--through prompt-pr|code`)
- `product.next` (`product next`, local `product-next`, `--through prompt-pr|code`)
- `product.start` (`product start`, local `product-start`, operand `run`, `--no-run`, `--agent` text with `codex|claude|gemini|agy` choices, `--through prompt-pr|code`, `--base`): form `pdd product start RUN [--no-run] [--agent codex|claude|gemini|agy|ENTRY] [--through prompt-pr|code] [--base BRANCH]` describes creating or reusing the scoped run issue and printing a `/pdd` handoff prompt (`--no-run` only prepares the issue; no interpreter calls). [Product](product.prompt.md) owns behavior.

## Autopilot routes

Catalog exactly 7 Autopilot routes, all executed by [Autopilot CLI and ledger](../autopilot/cli-and-ledger.prompt.md):

- `autopilot.start` (`autopilot start`, local `autopilot-start`): options `--mode` (`observe|auto`), `--provider` (text), `--concurrency` (`integer` `1..16`), `--profile` (`laptop|vm|custom`), `--min-free-ram-gb` (text), `--min-free-disk-gb` (text), `--max-cpu-load` (text), `--once` (flag), `--json` (flag). Form: `pdd autopilot start [--mode observe|auto] [--provider NAME] [--concurrency N] [--profile laptop|vm|custom] [--min-free-ram-gb G] [--min-free-disk-gb G] [--max-cpu-load L] [--once] [--json]`.
- `autopilot.stop` (`autopilot stop`, local `autopilot-stop`): options `--clear-breaker` (flag), `--json` (flag). Form: `pdd autopilot stop [--clear-breaker] [--json]`.
- `autopilot.status` (`autopilot status`, local `autopilot-status`): option `--json` (flag). Form: `pdd autopilot status [--json]`.
- `autopilot.tick` (`autopilot tick`, local `autopilot-tick`): options `--issue` (text), `--mode` (`observe|auto`), `--provider` (text), `--concurrency` (`integer` `1..16`), `--profile` (`laptop|vm|custom`), `--min-free-ram-gb` (text), `--min-free-disk-gb` (text), `--max-cpu-load` (text), `--dry-run` (flag), `--json` (flag). Form: `pdd autopilot tick [--issue N] [--mode observe|auto] [--provider NAME] [--concurrency N] [--profile laptop|vm|custom] [--min-free-ram-gb G] [--min-free-disk-gb G] [--max-cpu-load L] [--dry-run] [--json]`.
- `autopilot.cluster` (`autopilot cluster`, local `autopilot-cluster`): options `--apply` (flag), `--provider` (text), `--limit` (`integer` `1..200`), `--json` (flag). Form: `pdd autopilot cluster [--apply] [--provider NAME] [--limit N] [--json]`.
- `autopilot.investigate` (`autopilot investigate`, local `autopilot-investigate`): options `--provider` (text), `--json` (flag). Form: `pdd autopilot investigate [--provider NAME] [--json]`.
- `autopilot.eject` (`autopilot eject`, local `autopilot-eject`): operand `playbook` (text), options `--force` (flag), `--json` (flag). Form: `pdd autopilot eject PLAYBOOK [--force] [--json]`.

## Metrics route

- `metrics` (`metrics`, local `metrics`, [Universal Autopilot metrics CLI](metrics-command.prompt.md)): repeatable `--repo` (text, `repeat: true`), `--tz` (text), `--day-start` (text), `--days` (text), `--weeks` (text), `--by` (text, completion choices `day|week`), `--window` (text), `--since` (text), `--until` (text), `--scope` (text, completion choices `autopilot|all`), `--details` (flag), `--json` (flag), `--markdown` (flag), `--offline` (flag). Form: `pdd metrics [--repo OWNER/REPO] [--tz IANA] [--day-start HH:MM] [--days N|--weeks N|--window DUR|today|yesterday] [--by day|week] [--since ISO] [--until ISO] [--scope autopilot|all] [--details] [--markdown|--json] [--offline]`. Surfaced under the `Autopilot (pdd autopilot --help)` group in root help.

## Shell, help, and version routes

- `completion` (`completion bash|zsh`)
- `help` (`pdd`, `pdd --help`, `pdd -h`, `pdd help`, `pdd help prompting`, `pdd help all`, topic `prompting`)
- `version` (`--version`, quiet `-V`) and `version.detailed` (`-VV`, options `--verbose` and `--json`). In root `--help`, `pdd --version` (`Show CLI version.`) is the sole version line; `-V` stays quiet and `-VV` appears under `pdd help all` for detailed version diagnostics.

## Help text

Export the frozen `PUBLIC_HELP_TEXT` object with `heading`, `usageLine`, `quickStartLines`, `groups`, `advancedGroup` (`Advanced & plumbing`, shown only under `pdd help all` / `pdd --help --all` for `mcp`, `jobs`, `completion`, and `-VV`), `focusedHelpLines` (a single concise line <= 80 columns), `focusedCommandHelp` (clean, concise, `<= 79`-column everyday help templates for `setup`, `init`, `doctor`, `prove`, `update`, `test`, `.`, and `vector export`), `closingLines`, `learnLines`, and `promptingLines`. Keep every rendered non-installation-path line of root help, `focusedCommandHelp`, and `promptingLines` within 80 columns (`pdd help prompting` prints the full local package paths for `Skill:` and `Prompting guide:`). `usageLine` shows both direct execution (`pdd <PROMPT.md|STORY|.> [args...]`) and subcommands (`pdd <command> [options]`). Quick start highlights the 4-step setup flow and distinguishes the repository offer in setup from explicitly running init (`1. pdd setup`, `2. pdd doctor`, `3. pdd init`, `4. /pdd <task>` naming Claude, Codex `$pdd`, Gemini, Antigravity). `Core PDD workflow` orders everyday commands chronologically as people use them (`pdd status`, `pdd owner`, `pdd lint`, `pdd lint --ai` marked recommended, `pdd test`, `pdd <PROMPT.md|STORY|.>`, `pdd prove`, `pdd vector export`, `pdd update`). Align the updater description with the owner, prove, and vector export descriptions in root help. Groups have zero duplicate entries across groups and zero user-facing `sim`/`simulate`/`Simulator` or `Feature Map` wording. Groups order human-first: `Core PDD workflow`, `Product (pdd product --help)` (1 concise line), `Autopilot (pdd autopilot --help)`, `Cloud accounts (pdd accounts --help)`, and `Help`.

## Learn PDD

The catalog owns the Learn PDD and `pdd help prompting` templates; the CLI substitutes `PACKAGE_ROOT` without reading files.

```text
In PDD, prompts are the source. Code follows the prompts.
1. Orient: run pdd status [--changed] for prompts, Stories, and verify paths.
2. Prompt: prompts/NAME.prompt.md — plain English rules + ## Dependencies.
3. Story & Test: user_stories/STORY.md (## Acceptance criteria) +
   tests/STORY.json (or tests/runtime/ when native tests live in tests/).
4. Check: run pdd lint first (offline, 0 AI), then pdd test STORY.
5. Review: review each changed prompt in chat or GitHub PR review.
6. Build & Prove: code from approved prompts, then run pdd prove.
```

## Dependencies

- Read the full [Prompting guide](../../skills/pdd/references/prompting.md) before changing this prompt.
- [Argument parser](argument-parser.prompt.md) and [Runtime seam](runtime-seam.prompt.md) consume the catalog contract.

- The `accounts add` and `accounts import` provider choices include `agy` for native agy enrollment and import. Describe isolated sign-in or import and Cloud upload in their help forms.
