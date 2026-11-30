# Local command catalog

Serves as the single authoritative definition of every public `pdd` command route, operand, option, removed name, help group, and Learn PDD template. Shared by root help, focused help, the argument parser, and shell completion so command contracts stay consistent with zero excluded or private routes exposed.

## Dependencies

- [Public boundary](public-boundary.prompt.md): native authoring scope and shared local command policy.
- [Argument parser](argument-parser.prompt.md) and [Runtime seam](runtime-seam.prompt.md): consume the catalog contract.
- [Prompting guide](../../skills/pdd/references/prompting.md): authoring and generation standard.

## Domain decisions

- Every route declares a stable `id`, exact `prefix`, `local` disposition, operand and option specs, and plain help forms.
- Never expose excluded commands, private schemas or types, service flags, or removed `pdd workflow`, `pdd approve`, or `pdd dependencies` routes.

### Names

`NAMES` is the single authority for core command words: `{ test: 'test', lint: 'lint', run: 'run' }`. Help forms and completion derive `test` and `lint` from `NAMES`, and `runJobs` derives the Try job label from `NAMES.run`.

| Route id | Prefix | Local | Quiet words | Removed words |
|---|---|---|---|---|
| `check` | `test` | `runtime-check` | | `check` (replacement: `pdd test`) |
| `lint` | `lint` | `lint` | | `check` with `--lint` (replacement: `pdd lint`) |
| `try` | *(empty — direct execution)* | `runtime-try` | | `simulate`, `sim`, `try` (in `REMOVED_COMMANDS`: `Run pdd <PROMPT.md|STORY> instead.`) |

- Quiet words (`-V`) parse like their route prefix with nothing added; shell completion never suggests them.
- Removed words execute nothing: [argument parser](argument-parser.prompt.md#removed-names) refuses route-owned removed words (`check`, `check --lint`) and standalone `REMOVED_COMMANDS` (`simulate`, `sim`, `try`, `workflow` -> `/pdd`, `pdd prove`, `pdd autopilot`; `approve` -> review in chat or GitHub PR review) with exit `2` and zero side effects.

### Core PDD workflow routes

| Route id | Prefix | Local | Operands and options | Help form and notes |
|---|---|---|---|---|
| `setup` | `setup` | `setup` | `--yes`, `--upgrade`, text `--skills-dir` | `pdd setup [--yes] [--skills-dir PATH] [--upgrade]` |
| `init` | `init` | `init` | None | `pdd init` |
| `status` | `status` | `status` | Optional repeated text `path`; `--changed`, `--json` | `pdd status [PATH...] [--changed] [--json]` |
| `check` | `test` | `runtime-check` | Optional repeated text `story`; visible and hidden options listed below | 17 test forms listed below (includes [blind build](blind-build.prompt.md)) |
| `lint` | `lint` | `lint` (implies `--lint`) | Optional repeated text `story`; `--ai`, `--provider` (`codex\|claude\|gemini`), `--json`, `--local`, `--remote`, `--diff` (`optional-text`), `--base`, `--timeout` (`1..120`), `--max-calls` (`1..1000`), `--codex`, `--issue`, `--emit-v1`, `--write`, `--bind-criteria`; hidden `--model`, `--ai-emit-pack`, `--ai-emit-verify`, `--ai-apply` | Offline-first default (`0` AI, `0` network, `0` batch-state writes); `--ai` advisory read-only AI lint (`exit 0` on AI warnings); `--remote` hosted interpreter lint |
| `vector.export` | `vector export` | `vector-export` | Optional text `input`; text `--out`, `--story`, `--entry`, `--op`, `--criterion`; `--max-steps` (`integer` `1..1000`); flags `--split`, `--write`, `--json` | `pdd vector export [INPUT] [--out PATH] [--story PATH] [--entry PATH] [--op OP] [--criterion ID] [--max-steps N] [--split] [--write] [--json]`; converts `pdd.formal-vectors.v1` or Quint ITF traces into `pdd lint`-clean Short JSON companion vectors offline (dry-run unless `--write`) |
| `prove` | `prove` | `prove` | `--base`, `--focused`, `--test`, `--expect`, `--overlay`, `--setup`, `--timeout` (`1..120`), `--json` | `pdd prove [--base REF] [--focused] [--timeout MIN] [--json]`; `pdd prove --base REF --test CMD --expect TEXT [--overlay GLOB] [--setup CMD] [--timeout MIN] [--json]` |
| `try` | *(empty)* | `runtime-try` | Optional text `target` (`.prompt.md` / `app-map.json` with optional verbatim args, Story selector, or `.`); options listed below | Direct execution forms listed below |
| `files` | `files` | `project-files` | `--json` | `pdd files [--json]` ([files view](files.prompt.md)) |
| `owner` | `owner` | `file-owner` | Required repeated text `path`; `--json` | `pdd owner PATH... [--json]` ([file owner lookup](file-owner.prompt.md)) |
| `update` | `update` | `update-sync` | Optional repeated text `file`; text `--from`; flags `--branch`, `--all`, `--check`, `--json`; hidden `--write` (refused read-only, never in help or completion) | `pdd update [FILE...] [--from RANGE] [--branch] [--all] [--check] [--json]` ([Changed-map wrapper](update-sync.prompt.md)) |
| `contracts` | `contracts` | `contracts` | None | Local contract inspection |
| `contracts.sync` | `contracts sync` | `contracts-sync` | Flag `--write` | Local contract synchronization |
| `jobs` | `jobs` | `runtime-jobs` | None | `pdd jobs` |
| `mcp` | `mcp` | `mcp` | None | `pdd mcp` |
| `upgrade` | `upgrade` | `upgrade` | Flag `--main` | `pdd upgrade [--main]` |
| `doctor` | `doctor` | `doctor` | Flag `--json` | `pdd doctor [--json]`; read-only host check for Node, competing installs, login-shell `PATH` parity, agent skills, MCP configs, and `gh` sign-in |

#### `check` (`pdd test`) options and forms

| Category | Options |
|---|---|
| Visible | `--target` (`code`, `both`), `--ports` (`sim`, `simulated`, `real`), `--affected`, `--journeys`, `--lf`, `--cache-clear`, `--fresh`, `--json`, `--details`, `--timeout` (`1..120`), `--batch-timeout` (`1..1440`), `--max-calls` (`1..1000`), `--max-total-calls` (`1..999999`), `--no-restart-replacement`, `--live-local`, `--command-manifest`, `--allow-live-writes`, `--read`, `--retry`, `--retry-unresolved`, `--reconcile` (`uuid-or-batch`), `--reconcile-stale`, `--explain-bindings`, `--files`, `--app-map`, `--screen`, `--drawing`, `--look`, `--blind-build`, `--builds` (`1..2`), `--agent`, `--resume` |
| Hidden | `--lint`, `--local`, `--remote`, `--diff`, `--base`, `--codex`, `--issue`, `--emit-v1`, `--write`, `--bind-criteria`, `--request` |

<details>
<summary>Catalogued pdd test help forms</summary>

- `pdd test --target code [PATH|STORY...] [--ports real] [--json]`
- `pdd test --target both [STORY...] [--ports real] [--fresh] [--max-calls N] [--timeout MIN] [--json]`
- `pdd test --affected [--cache-clear] [--json] [--details] [--timeout MIN] [--max-calls N]`
- `pdd test --affected --files [--app-map PATH] [--json]`
- `pdd test --journeys [JOURNEY] [--max-calls N]`
- `pdd test [PATH|STORY...] [--lf] [--cache-clear] [--fresh] [--json] [--details] [--timeout MIN] [--batch-timeout MIN] [--max-calls N]`
- `pdd test [PATH|STORY...] --live-local --command-manifest PATH [--allow-live-writes] [--json] [--details] [--timeout MIN] [--max-calls N]`
- `pdd test [PATH|STORY...] [--max-total-calls N] [--no-restart-replacement] [--max-calls N] [--timeout MIN] [--json]`
- `pdd test --read [BATCH|CALL_ID] [--json] [--details] [--timeout MIN]`
- `pdd test --retry BATCH [--json] [--details] [--timeout MIN]`
- `pdd test --retry-unresolved BATCH [--json] [--details] [--timeout MIN] [--batch-timeout MIN] [--max-calls N] [--max-total-calls N] [--fresh]`
- `pdd test --reconcile REQUEST_ID|BATCH [--json]`
- `pdd test --reconcile-stale [--json]`
- `pdd test --explain-bindings [STORY...] [--json]`
- `pdd test --files [PATH|STORY...] [--app-map PATH] [--json]`
- `pdd test --screen URL --drawing PATH [--look] [--json]`
- `pdd test --blind-build [STORY...] [--builds 1|2] [--agent NAME] [--timeout MIN] [--json]`
- `pdd test --blind-build --resume ID [--timeout MIN] [--json]`

</details>

#### `try` (direct execution) options and forms

| Aspect | Specification |
|---|---|
| Options | `--product`, `--parts`, `--journey`, `--agent`, `--tab` (`call\|screen\|terminal\|world`), `--new`, `--fresh`, `--live-local`, `--command-manifest`, `--allow-live-writes`, `--page`, `--cli`, `--shell`, `--save-last`, `--serve` (`optional-integer` `1..65535`, default `8080`), `--allow-origins` (text), `--trust-proxy` (flag), `--serve-token` (text), `--serve-header` (text), `--max-calls` (`1..1000`), `--no-open`, `--stop`, `--app-map`, `--no-wait`, `--data`, `--show-data`, `--quiet`, `-q` |
| Forms | `pdd [OPTIONS] <PROMPT.md\|STORY\|.> [ARGS...]`; foreground owner-local command Story runs `pdd <STORY\|.> --live-local --command-manifest PATH [--allow-live-writes] [--new] [--max-calls N] [--tab call\|screen\|terminal\|world] [--no-open]`; explicit `--page`, `--cli [--shell]`, `--serve [PORT] [--allow-origins CSV] [--trust-proxy] [--serve-token TOKEN] [--serve-header NAME]`, `--product`, `--save-last [STORY]`, `--stop [STORY\|PROMPT.md]` |

### Cloud accounts routes

All 18 routes carry local disposition `accounts` ([Cloud accounts CLI](accounts-cli.prompt.md)): `accounts`, `accounts.list`, `accounts.status`, `accounts.add`, `accounts.import`, `accounts.use`, `accounts.next`, `accounts.codex` (`passthrough: true`), `accounts.sync` (hidden `--print-codex-home`), `accounts.auto`, `accounts.pause`, `accounts.unpause`, `accounts.share`, `accounts.accept`, `accounts.unshare`, `accounts.leave`, `accounts.remove`, and `accounts.log`.

### Product and graph routes

| Route id | Prefix | Local | Operands and options | Notes |
|---|---|---|---|---|
| `product.status` | `product status` | `product-status` | `--json`, `--through prompt-pr\|code` | [Product](product.prompt.md) |
| `product.next` | `product next` | `product-next` | `--through prompt-pr\|code` | [Product](product.prompt.md) |
| `product.start` | `product start` | `product-start` | Operand `run`; `--no-run`, `--agent` (text, choices `codex\|claude\|gemini\|agy`), `--through prompt-pr\|code`, `--base` | Form `pdd product start RUN [--no-run] [--agent codex\|claude\|gemini\|agy\|ENTRY] [--through prompt-pr\|code] [--base BRANCH]`; creates or reuses scoped run issue and prints `/pdd` handoff prompt (`--no-run` only prepares issue; zero interpreter calls) |
| `product.contracts` | `product contracts` | `contracts` | None | Contract view |
| `graph` | `graph` | `issue-dependency-graph` | `--open`, `--issue`, `--repo` | Dependency graph |

### Autopilot and metrics routes

All 7 Autopilot routes execute via [Autopilot CLI and ledger](../autopilot/cli-and-ledger.prompt.md); `metrics` executes via [Universal Autopilot metrics CLI](metrics-command.prompt.md) and surfaces under `Autopilot (pdd autopilot --help)` in root help.

| Route id | Prefix | Local | Operands and options | Help form |
|---|---|---|---|---|
| `autopilot.start` | `autopilot start` | `autopilot-start` | `--mode` (`observe\|auto`), `--provider` (text), `--once`, `--json` | `pdd autopilot start [--mode observe\|auto] [--provider NAME] [--once] [--json]` |
| `autopilot.stop` | `autopilot stop` | `autopilot-stop` | `--clear-breaker`, `--json` | `pdd autopilot stop [--clear-breaker] [--json]` |
| `autopilot.status` | `autopilot status` | `autopilot-status` | `--json` | `pdd autopilot status [--json]` |
| `autopilot.tick` | `autopilot tick` | `autopilot-tick` | `--issue` (text), `--mode` (`observe\|auto`), `--provider` (text), `--dry-run`, `--json` | `pdd autopilot tick [--issue N] [--mode observe\|auto] [--provider NAME] [--dry-run] [--json]` |
| `autopilot.cluster` | `autopilot cluster` | `autopilot-cluster` | `--apply`, `--provider` (text), `--limit` (`integer` `1..200`), `--json` | `pdd autopilot cluster [--apply] [--provider NAME] [--limit N] [--json]` |
| `autopilot.investigate` | `autopilot investigate` | `autopilot-investigate` | `--provider` (text), `--json` | `pdd autopilot investigate [--provider NAME] [--json]` |
| `autopilot.eject` | `autopilot eject` | `autopilot-eject` | Operand `playbook` (text); `--force`, `--json` | `pdd autopilot eject PLAYBOOK [--force] [--json]` |
| `metrics` | `metrics` | `metrics` | Repeatable `--repo` (text, `repeat: true`), text `--tz`, `--day-start`, `--window`, `--since`, `--until`; flags `--json`, `--markdown`, `--offline` | `pdd metrics [--repo OWNER/REPO] [--tz IANA] [--day-start HH:MM] [--window DUR\|today\|yesterday] [--since ISO] [--until ISO] [--markdown\|--json] [--offline]` |

### Shell, help, and version routes

- `completion`: `completion bash|zsh`.
- `help`: `pdd`, `pdd --help`, `pdd -h`, `pdd -help`, `pdd help`, `pdd help prompting` (topic `prompting`).
- `version` (`--version`, quiet `-V`) and `version.detailed` (`-VV`).

### Help text

- Export frozen `PUBLIC_HELP_TEXT` with fields `heading`, `usageLine`, `quickStartLines`, `groups`, `focusedHelpLines`, `closingLines`, `learnLines`, and `promptingLines`.
- Keep every rendered non-installation-path line of root help and `promptingLines` within `80` columns (`Skill:` and `Prompting guide:` print full local package paths).
- `usageLine` displays both direct execution (`pdd <PROMPT.md|STORY|.> [args...]`) and subcommands (`pdd <command> [options]`).
- `quickStartLines` highlights the 4-step workflow (`pdd setup`, `pdd init`, `/pdd`, `pdd prove`), and `Core PDD workflow` leads with `pdd <PROMPT.md|STORY|.>` on the Prompt Interpreter.
- `groups` has zero duplicate entries across groups, zero user-facing `sim`/`simulate`/`Simulator` wording, and keeps human-first order: `Core PDD workflow`, `Product & graph (pdd product --help)`, `Autopilot (pdd autopilot --help)`, `Cloud accounts (pdd accounts --help)`, and `Shell & help`.

### Learn PDD

The catalog owns the Learn PDD and `pdd help prompting` templates; the CLI substitutes `PACKAGE_ROOT` without reading files.

```text
In PDD, prompts are the source. Code follows the prompts.
1. Orient: run pdd status [--changed] for prompts, Stories, and Feature Map.
2. Prompt: prompts/NAME.prompt.md — plain English rules + ## Dependencies.
3. Story & Test: user_stories/STORY.md (## Acceptance criteria) +
   tests/STORY.json (or tests/runtime/ when native tests live in tests/).
4. Check: run pdd lint first (offline, 0 AI), then pdd test STORY.
5. Review: review each changed prompt in chat or GitHub PR review.
6. Build & Prove: code from approved prompts, then run pdd prove.
```

## Operations

Module: `src/command-catalog.mjs` (exports frozen data contracts; no runtime functions).

| Export | Type | Contents |
|---|---|---|
| `PUBLIC_COMMAND_ROUTES` | Frozen route array | Authoritative public command route definitions |
| `PUBLIC_COMMAND_IDS` | Frozen string array | Stable public route IDs |
| `PUBLIC_COMMAND_MANIFEST` | Frozen manifest array | Ordered help forms and descriptions |
| `REMOVED_COMMANDS` | Frozen map/list | Standalone retired commands and refusal guidance |
| `NAMES` | Frozen object | `{ test: 'test', lint: 'lint', run: 'run' }` |
| `PUBLIC_HELP_TEXT` | Frozen object | Root help, focused help note, Learn PDD, and prompting topic templates |
| `BUNDLED_WORKFLOW_NAMES` | Frozen string array | `['feature', 'bug', 'small-change', 'product']` |
