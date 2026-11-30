# Local authoring-kit CLI

Parses and dispatches every public `pdd` command while rendering root, focused, and topic help from the local command catalog. Keeps startup fast through lazy per-route imports, separates local offline workflows from hosted interpreter calls, and applies uniform stream, error, skill-sync, and release-notice rules.

## Dependencies

- [Command catalog](command-catalog.prompt.md): route specs, manifest forms, and `PUBLIC_HELP_TEXT` (heading, usage, quick-start, groups, Learn PDD, and prompting topic).
- [Argument parser](argument-parser.prompt.md): command validation, direct-run parsing, and exact `CommandInputError` messages.
- [Public alpha boundary](public-boundary.prompt.md): native authoring scope and shared local command policy.
- [PDD to Runtime seam](runtime-seam.prompt.md#public-contract): Runtime command and reader dispatch (`check`, `lint`, `runTry`, `jobs`, `mcp`, `contracts`, `causeText`).
- [Skills install](skills-install.prompt.md), [agent MCP setup](agent-mcp-setup.prompt.md), [project setup](project-setup.prompt.md), and [CLI upgrade](cli-upgrade.prompt.md): skill install and sync, MCP registration, repo init, and CLI upgrades.
- [Host doctor](doctor.prompt.md), [PATH diagnostics](path-diagnostic.prompt.md), and [cached release notice](release-notice.prompt.md): read-only host doctor, PATH conflict reporting, and 24-hour update notices.
- [Detailed version](interpreter-version.prompt.md): single `runDetailedVersion` call for `-VV`.
- [Repo status](status.prompt.md), [Files view](files.prompt.md), [File owner lookup](file-owner.prompt.md), and [Changed-map wrapper](update-sync.prompt.md): offline local inspection and sync wrappers.
- [Repo hygiene and extensible project lint](repo-hygiene-lint.prompt.md), [Adaptive AI lint](ai-lint.prompt.md), [Codex lint](codex-lint.prompt.md), [Formal-to-Vector Short JSON export](vector-export.prompt.md), and [Stateless proof](prove.prompt.md): offline and AI lint, vector export, and merge-base proof dispatch.
- [Compiled Story checker](compiled-test.prompt.md), [Blind build](blind-build.prompt.md), and [Both targets](target-both.prompt.md): local code-target, blind-build, and dual-target test dispatch.
- [Product](product.prompt.md), [Issue dependency graph](issue-dependency-graph.prompt.md), [Cloud accounts CLI](accounts-cli.prompt.md), [Autopilot CLI and ledger](../autopilot/cli-and-ledger.prompt.md), and [Universal Autopilot metrics CLI](metrics-command.prompt.md): product, graph, accounts, Autopilot, and metrics dispatch.
- [Prompting guide](../../skills/pdd/references/prompting.md): authoring and generation standard.

## Domain decisions

```mermaid
flowchart TD
  Argv["Receive argv and dependencies"] --> Parse["Parse argv via catalog parser"]
  Parse -->|Input or removed error| Err2["Write error to stderr and exit"]
  Parse -->|Help or completion| LocalFast["Render help or completion locally"]
  Parse -->|Version| Ver{"Ordinary or detailed version?"}
  Ver -->|Ordinary| VerOrd["Print version, check skills, PATH, notice"]
  Ver -->|Detailed| VerDet["Read version and run detailed helper"]
  Parse -->|Command route| Sync["Run fail-open user skill sync when eligible"]
  Sync --> Guard{"Pre-dispatch route guards pass?"}
  Guard -->|No| Err2
  Guard -->|Yes| Dispatch["Lazily import and invoke route handler"]
  Dispatch --> Notice["Emit cached release notice when eligible"]
  Notice --> Done["Return integer exit code"]
```

### Core invariants, streams, and lazy loading

- Parse `argv` with `parseArgv` from [Argument parser](argument-parser.prompt.md) before reading skills or invoking any dependency with external effects; invalid syntax calls zero runtime resources and uses no private fallback.
- On `CommandInputError` (including any [removed name](argument-parser.prompt.md#removed-names): `check`, `try`, `simulate`, `sim`, `workflow`, `approve`), print its single message once to `stderr`, leave `stdout` empty, and return exit code `2` with zero side effects (no help, PATH probe, skill check, sign-in, file read, or interpreter call).
- Keep `stdout` for successful values and `stderr` for diagnostics; every line written to `stdout` or `stderr` ends with one newline.
- On an unexpected error in a runtime or local route, keep its fixed safe line and append `Reason: <cleaned first line>` via `causeText` from [Runtime seam](runtime-seam.prompt.md).
- Dynamically import per-route implementations (`runtime-seam.mjs`, `project-setup.mjs`, `skills-install.mjs`, `agent-mcp-setup.mjs`, `path-diagnostic.mjs`, `completion.mjs`, `setup/cli-upgrade.mjs`, `core/status.mjs`, etc.) so `pdd --help` and `pdd --version` never import `runtime-seam.mjs`.
- Read shared helpers (`causeText`, `gitContext`, `PACKAGE_ROOT`, `resolvePddStateBase`) from `src/shared/*`.
- Keep imports and injection defaults self-contained with no private transport or backend dependency. Native integration uses linked public APIs; Runtime bindings cover only declared operations and supplied replies while unrelated effects remain native.

### Help rendering

- [Command catalog](command-catalog.prompt.md#help-text) owns `PUBLIC_HELP_TEXT` and `PUBLIC_COMMAND_MANIFEST` (forms, descriptions, order, Learn PDD, and prompting topic). This dispatcher owns only the common wrapper, `PACKAGE_ROOT` substitution, line wrapping, and prefix filtering — never a second help table.
- `pdd` prints no guide text: help names installed skill and guide paths and prints [Learn PDD](command-catalog.prompt.md#learn-pdd) so the agent loads `/pdd` and references on demand.
- **Root help** (`pdd`, `pdd --help`, `pdd -h`, `pdd -help`, `pdd help`): print heading, blank line, `usageLine`, blank line, `Quick start:` + `quickStartLines`, blank line, each `{ title, lines }` group separated by one blank line, blank line, `focusedHelpLines`, `learnLines` (with `PACKAGE_ROOT` substituted), blank line, and `closingLines`.
- **Focused help** (`pdd WORDS --help`): print heading, blank line, and only matching `PUBLIC_COMMAND_MANIFEST` entries starting with `pdd WORDS` (or all direct `try` forms when `helpPrefix` is `['.']`), with no root footer.
  - Wrap forms (preserving balanced nested brackets like `[--diff [BASE]]` and breaking overlong `|` enums cleanly) and descriptions to at most `80` columns.
- **`pdd help prompting`:** print catalog heading, blank line, `promptingLines`, blank line, and the two path lines, substituting `PACKAGE_ROOT` with absolute `packageRoot` (parent folder of `src/`, never `cwd` or the user's repo) without reading any file.
- Removed names receive no help even with a help flag or after `help`. Help exits `0`, writes empty `stderr`, and triggers zero PATH, runner, network, or auth effects.

### Version and detailed version dispatch

- Read the package-root version via `readPackageVersion({ packageRoot })` (defaulting to local `package.json`, returning `{ ok, version }`, with `false`/empty version on unreadable, malformed, or missing metadata; blank or non-string versions fail with ordinary unreadable-version stderr and exit `1`).
- **Ordinary version (`--version`, `-V`):**
  - Print only `<version>\n` to `stdout` (no package name or prefix), with zero token or network access.
  - Call `findSkills` (bound by Runtime `skills.findSkills` wrapping its array as `{ results }`, called only on ordinary version) with setup args plus `codexHome` when `CODEX_HOME` is set.
  - Print stale warnings to `stderr` when `stale` is `'older'` or `staleSkills` has an older entry, and warn on `stderr` whenever `result.retiredSkills` is non-empty (naming folder and retired skills, advising `pdd setup` for user folders).
  - Call [PATH diagnostics](path-diagnostic.prompt.md) in conflict-only (`mode: 'version'`) mode and print lines to `stderr` while keeping `stdout` unchanged.
  - Call [cached release notice](release-notice.prompt.md) `checkReleaseNotice` (or injected `releaseNotice` with `releaseNoticePorts`) and print any update line to `stderr`.
  - Any failure in skill discovery, PATH diagnostics, or release notice prints nothing (or degrades safely) and never alters `stdout` or exit code `0`.
- **Detailed version (`-VV`, `version-detailed`):**
  - Read package-root version first; if unreadable, keep ordinary unreadable-version stderr and exit `1` without calling the helper.
  - Call [detailed version](interpreter-version.prompt.md) `runDetailedVersion` once with `{ version, env }` (passing invocation `env` unchanged so the helper owns address-port projection and forwards native env to its credential process).
  - Write returned `stdout` and `stderr` unchanged and return its `exit_code`. Run no PATH diagnostic, skill discovery, setup, or workflow.
  - On helper import or call throw, print the helper's unknown result for the already-read local version and exit `0` with no raw exception text.

### Setup, doctor, init, status, upgrade, and lifecycle hooks

`setup [--yes] [--skills-dir PATH] [--upgrade]` is laptop-wide: it never edits repo files (`CLAUDE.md`, `AGENTS.md`, `.gitignore`, `pdd.json`), never calls `setupProject` or `ignorePddFolder`, never probes coding-agent logins, and never asks Autopilot questions. No installer script ships in this package; `setup` is the supported install check. Every setup step runs even if another fails; exit `1` if any step failed, else `0`.

| Setup step | Action and exact output rules |
|---|---|
| 1. GitHub CLI check *(skipped with `--upgrade`)* | Run non-blocking `gh auth token`. Non-empty token prints `GitHub CLI (gh) sign-in detected (for promptdriven.ai).`; missing or signed out prints ``GitHub CLI (gh) is not signed in — run `gh auth login` or visit https://promptdriven.ai/login (continuing setup).`` (never blocks exit `0` or claims a live network check). |
| 2. Skills sync | Call [skills install](skills-install.prompt.md) `setupSkills({ packageRoot, cwd, home, claudeConfigDir, env, codexHome, skillsDir })` (`home` from `env.HOME` or OS homedir; `CLAUDE_CONFIG_DIR`). Targets user global roots (`~/.agents/skills`, `~/.claude/skills` unless Claude plugin is installed, `~/.gemini/config/skills` when Antigravity is detected), or ONLY `skillsDir` when `--skills-dir` is given. Shorten `$HOME` paths to `~/...` in status lines (keep exact paths outside `$HOME` and in error/stale lines). |
| 2a. Per-agent skill lines | Print `pluginManaged` skip lines (plus cleanup error). For every agent with removed retired skills/symlinks, print `Removed retired PDD skills from <displayRoot>: <summary>` (all names if `<= 3`; `<first>, <second>, +<rest> more (<total> total)` if `> 3`). Print `Updated N PDD skills in ROOT: NAMES` or `Installed N PDD skills to ROOT: NAMES` (`NAMES` joined by `, ` in `PDD_SKILL_NAMES` order; singular `skill` when `N` is `1`), or `PDD skills found in FOLDER` (omitted in `--upgrade` mode along with idle `Done!` when unchanged). Agent failure prints `pdd setup: the PDD skills could not be installed in ROOT (REASON).` to `stderr`. In `--upgrade` mode, run read-only `findSkills` after sync to surface remaining project-local, secondary, or plugin-adjacent stale/retired skills. |
| 2b. Stale-skill line *(shared with `--version`)* | `PDD skills in FOLDER are older than pdd VERSION. DETAILS. For copies installed by pdd in user folders, run: pdd setup. For other copies, run: npx skills add promptdriven/pdd -g -a codex -a claude-code -y`. Use `differ from the skills of pdd VERSION` for `'differs'`, omit ` -g` when `FOLDER` is `<cwd>/.agents/skills`, `<cwd>/.codex/skills`, or `<cwd>/.claude/skills`, list affected skills and installed versions from `staleSkills` in `DETAILS` (omit ` DETAILS.` if empty), and always print `npx skills add` (never `npx skills update`). |
| 3. MCP registration | Call [agent MCP setup](agent-mcp-setup.prompt.md) `setupAgentMcp({ env, packageRoot }, { stdin, stdout, stderr, confirm, interactive, yes, upgradeOnly: upgrade })`. `--yes` applies without prompting; `--upgrade` silently refreshes only already-registered stale entries; non-interactive without `--yes`/`--upgrade` skips safely; TTY shows 1-line-per-agent `~/` summary and prompts `[y/N/d]` (`d` expands exact JSON/TOML diffs). Only registration requires consent; earlier actions stay intact. |
| 4. PATH & host warnings *(skipped with `--upgrade`)* | Call [PATH diagnostics](path-diagnostic.prompt.md) (`mode: 'setup'`, quiet when clean, conflict report on `stderr` when shadowed) and `formatHostInstallWarnings` (or injected `hostInstallWarnings`) on `stderr` for competing installs or login-shell splits. Diagnostic failures never block setup. |

| Command / hook | Dispatch and rules |
|---|---|
| `doctor [--json]` | Dispatch to [Host doctor](doctor.prompt.md) `runDoctor({ cwd, env, packageRoot, json }, { stdout, stderr, ...doctorPorts })` (or injected `doctor`). Read-only; skips skill sync, release notice, and top-level `pathDiagnostic`. Exits `0` healthy, `1` actionable issues, `2` invalid args. |
| `init` | Call [project setup](project-setup.prompt.md) `initProject({ cwd, packageRoot })` (or injected `setupProject`) to upsert the 4-line PDD block in `CLAUDE.md` (if present) else `AGENTS.md` without editing `.gitignore`. Print `Wrote the PDD block in FILE.` or `FILE already has this PDD block. No change.` plus detected stack/test command; exit `0`, or `stderr` + exit `1`. |
| `status [PATH...] [--changed] [--json]` | Call [repo status](status.prompt.md) `runStatus({ cwd, paths, changed, json }, { stdout, stderr })`. Zero network or AI calls. |
| `upgrade [--main]` | Lazily import [CLI upgrade](cli-upgrade.prompt.md) (`cliUpgrade` or `./setup/cli-upgrade.mjs`, zero Autopilot imports) and call `runCliUpgrade({ env, stdout, stderr, main, packageRoot, home, cwd }, cliUpgradePorts)`; return `exitCode`. |
| Pre-dispatch skill sync | On normal CLI routes — excluding `help`, `version`, `version-detailed`, `completion`, `project-files`, `file-owner`, `status`, `init`, `update-sync`, `mcp`, `setup`, `doctor`, `upgrade`, all 7 `autopilot-*`, `metrics`, `accounts` with `--quiet`, and any command with `--json` in `plan.options` or `argv` — call `syncOwnedUserSkills({ packageRoot, home, claudeConfigDir, codexHome, stateRoot, env })` fail-open (`home` from `env.HOME` or OS homedir; `stateRoot` from `env.PDD_STATE_DIR`). If `updated` is non-empty and `stderr` is a TTY, print `Updated PDD skills to VERSION (FOLDERS).` to `stderr`. |
| Post-command release notice | On interactive non-help, non-completion, non-JSON routes (`stderr` is a TTY or `releaseNotice` injected) — excluding discovery routes, `--json`, `test --files` (including `--affected --files`), `project-files`, `setup`, `doctor`, `init`, `status`, `lint`, `prove`, `update-sync`, `upgrade`, all 7 `autopilot-*`, and `metrics` — call `checkReleaseNotice` after completion and print any update line to `stderr` without changing `stdout` or exit code. |

### Lint, vector export, prove, and local inspection dispatch

| Local route | Target module and call | Key guards and isolation |
|---|---|---|
| `lint` (default) | `src/core/lint/run-local-lint.mjs` `runLocalLint` for `pdd lint [STORY...] [--diff [BASE]] [--json]` | Offline (`0` AI, `0` network, `0` batch writes); enforces [Repo hygiene lint](repo-hygiene-lint.prompt.md) structural and `pdd.json` `"lint"` rules |
| `lint --local` | `runLocalLint`, or [Runtime seam](runtime-seam.prompt.md) `lint` when repo-wide or selected targets exercise scenario `.json` files (or explicit prompt targets in a scenario-bearing repo) | Offline (`0` AI/network); upfront `resolveLintScope` collects deterministic project errors |
| `lint --ai` (and hidden `--ai-emit-pack`, `--ai-emit-verify`, `--ai-apply`) | [Adaptive AI lint](ai-lint.prompt.md) `runAdaptiveAiLint` | Accepts `--diff`, `--base`, `--provider`, hidden `--model`, `--json`, `--timeout`; exit `2` on conflicting `--codex`/`--remote`/`--local`/`--emit-v1`/`--write`/`--bind-criteria`/`--max-calls` or `--provider`/`--model` without `--ai` (or on `pdd test`) |
| `lint --codex` | [Codex lint](codex-lint.prompt.md) | Read-only Codex lint |
| `lint --remote` / `--emit-v1` / `--write` / `--bind-criteria` | [Runtime seam](runtime-seam.prompt.md) `lint` | Hosted interpreter lint |
| `vector-export` | [Formal-to-Vector Short JSON export](vector-export.prompt.md) `runVectorExport` | Offline (`0` AI, `0` network); skips skill sync and release notice |
| `prove` | [Stateless proof](prove.prompt.md) `runProve` | Offline merge-base and isolated bug-contrast proof |
| `project-files` | [Files view](files.prompt.md) `runProjectFiles({ cwd, json }, { stdout, stderr })` | Local read-only; no Runtime client, token, or skill install |
| `file-owner` | [File owner lookup](file-owner.prompt.md) `runOwner({ cwd, paths, json }, { stdout, stderr })` | Local read-only; no Runtime client, token, or skill install |
| `update-sync` | [Changed-map wrapper](update-sync.prompt.md) `runUpdateSync` (fallback `runUpdate`) with `{ cwd, files, from, branch, all, check, write, json }` (`FILE` -> `files`, `--from`, `--branch`, `--all`, `--check`, `--write`, `--json`) | Read-only (zero `.pdd/sync/` sidecars; hidden `--write` refused exit `2`); unexpected error prints one finite `stderr` line and exits `1`; no Runtime client or AI subprocess |

### Test, runtime, jobs, MCP, and contracts dispatch

Validate all `runtime-check` and `runtime-try` flag combinations fail-closed with exit `2` before importing runtime modules.

| Route or guard | Target and validation rules |
|---|---|
| `pdd test --blind-build` *(checked before `--target code`)* | Route to [Blind build](blind-build.prompt.md) `runBlindBuild({ root: cwd, words, builds, agent, timeout, resume, json }, { stdout, stderr, env })` without contacting the interpreter (`--builds` default `1`, `--timeout` default `30`, optional `--target code`). Refuse any other test option (including `--target` other than `code`), Story selections or `--builds`/`--agent` with `--resume`, and `--builds`/`--agent`/`--resume` without `--blind-build` (exit `2`). |
| `pdd test --target code` | Route to [Compiled Story checker](compiled-test.prompt.md) without contacting the interpreter; accept `--json`, `--ports`, and Story selections; reject other test options (exit `2`). |
| `pdd test --target both` | Route to [Both targets](target-both.prompt.md) `runTargetBoth({ root: cwd, words, options, json }, { stdout, stderr, env })`; accept `--fresh`, `--max-calls`, `--timeout`, `--json`, `--ports`, and Story selections; reject other test options before running (exit `2`). |
| `--ports` and `test --lint` guards | Refuse `--ports` unless `--target code` or `--target both` is set; refuse `--live-local`, `--command-manifest`, `--allow-live-writes`, `--ports`, and `--retry-unresolved` on `pdd test --lint` (exit `2`). |
| `--live-local` guards | Refuse `--command-manifest` or `--allow-live-writes` without `--live-local`, refuse `--live-local` without a non-blank `--command-manifest`, and refuse standalone `.prompt.md` or `app-map.json` operands with `--live-local` (exit `2`). |
| `--live-local` incompatible modes | Refuse with `test` modes (`--lint`, `--codex`, `--local`, `--remote`, `--target`, `--ports`, `--read`, `--retry`, `--retry-unresolved`, `--reconcile`, `--reconcile-stale`, `--files`, `--explain-bindings`, `--app-map`, `--screen`, `--drawing`, `--look`, `--emit-v1`, `--write`, `--bind-criteria`, `--affected`, `--journeys`, `--lf`, `--cache-clear`, `--diff`, `--base`, `--issue`, `--request`) or direct-run modes (`--product`, `--parts`, `--journey`, `--stop`, `--save-last`, `--no-wait`, `--agent`, `--cli`, `--shell`, `--serve`, `--data`, `--show-data`, `--quiet`, `-q`) (exit `2`). |
| Remaining `runtime-check` / `runtime-try` | Dispatch to [Runtime seam](runtime-seam.prompt.md#public-contract) `check` and `runTry`. |
| `runtime-jobs` | Dynamically import [Runtime seam](runtime-seam.prompt.md) (or injected `slots` calling `jobs` or `runJobs`), pass `env`, `stdout`, `stderr`, return its exit code (no repo, `gh`, `fetch`, skill, PATH, or workflow runner). Listing failure prints one finite cause and returns `5`. |
| `mcp` | Dynamically import [Runtime seam](runtime-seam.prompt.md) (or injected `mcpServer` calling `mcp` or `runMcp`) and return `mcp({ cwd, env }, { stdin, stdout, stderr })`. Zero PATH, skill, or `stdout` chatter (`stdout` belongs exclusively to MCP); startup error prints one finite cause to `stderr` and returns `1`. |
| `contracts`, `contracts-sync` | Dynamically import [Runtime seam](runtime-seam.prompt.md) (or injected `contracts` calling `contracts` or `runContracts`) with words `[]` or `['sync']`, parsed options unchanged, `cwd`, and `env`/`stdout`/`stderr`. Zero runtime auth, slot admission, skill discovery, or PATH probing; thrown error prints one finite local cause and returns `5`. |

### Product, graph, Autopilot, metrics, and accounts dispatch

| Local route | Module and call | Output, error, and isolation rules |
|---|---|---|
| `product-status`, `product-next`, `product-start` | Dynamically import [Product](product.prompt.md) (injectable module/ports); resolve `cwd` via `gitContext(cwd, ports)` (injectable as `dependencies.gitContext`) and pass `toplevel` as `cwd` to `runProduct({ command, run, noRun, agent, json, cwd, packageRoot, ... }, ports)`, forwarding `through` only when `--through` is set and `base` only when `--base` is set | Missing repo context, missing export, malformed reply, or throw prints one finite `stderr` diagnostic and exits `1` before any GitHub or runtime mutation. Write returned message once to `stdout` on exit `0`, else `stderr`. Zero PATH, auth, or runtime-client imports. |
| `issue-dependency-graph` (`pdd graph`) | Injected `issueGraph` (default `src/issue-dependency-graph.mjs`) `runIssueGraph({ cwd, repository, issue, open }, issueGraphPorts)` (`open` Boolean) | Print message to `stdout` on exit `0`, else `stderr`; on throw print one finite diagnostic and return `1`. |
| 7 Autopilot routes (`autopilot-start`, `autopilot-stop`, `autopilot-status`, `autopilot-tick`, `autopilot-cluster`, `autopilot-investigate`, `autopilot-eject`) | Lazily import [Autopilot CLI and ledger](../autopilot/cli-and-ledger.prompt.md) (`dependencies.autopilot` or `./autopilot/cli-and-ledger.mjs`, never on `--help`/`--version`/completion) and call `runAutopilotCommand({ subcommand: plan.local.slice(10), args: [...plan.operands], flags: { ...plan.options }, cwd, env, deps: autopilotPorts })` | Validate integer `exitCode` in `0..255`; write non-empty `stdout`/`stderr` with one trailing newline; invalid reply or throw writes `Autopilot failed.` plus `reason(error)` to `stderr` and returns `1`. |
| `metrics` (`pdd metrics`) | Lazily import [Universal Autopilot metrics CLI](metrics-command.prompt.md) (`dependencies.metrics` or `./cli/metrics-command.mjs`) and call `runMetricsCommand({ options: { ...plan.options }, cwd, env, deps: metricsPorts })` | Validate integer `exitCode` in `0..255`; write non-empty `stdout`/`stderr` with one trailing newline; invalid reply or throw writes `Metrics failed.` plus `reason(error)` to `stderr` and returns `1`. |
| `accounts` | Dynamically import [Cloud accounts CLI](accounts-cli.prompt.md) (`dependencies.accountsCli` or `./accounts-cli.mjs`) and call `runAccountsCli({ commandId: plan.commandId, operands: [...plan.operands], options: { ...plan.options }, cwd, env, stdin }, accountsPorts)` | Write non-empty `result.message` to `stdout` on exit `0` or `stderr` otherwise; keep `stdout` silent when `result.message` is empty (such as `pdd accounts sync --quiet`). |

## Operations

Module: `src/pdd-cli.mjs`.

Optional `dependencies` substitutions (not CLI flags): `cwd`, `env`, `packageRoot`, `stdin`, `stdout`, `stderr`, `confirm`, `interactive`, `readPackageVersion`, `findSkills`, `syncOwnedUserSkills`, `setupSkills`, `setupProject`, `initProject`, `projectStatus`, `setupAgentMcp`, `cliUpgrade`, `cliUpgradePorts`, `doctor`, `doctorPorts`, `hostInstallWarnings`, `pathDiagnostic`, `releaseNotice`, `releaseNoticePorts`, `interpreterVersion`, `interpreterVersionPorts`, `localLint`, `proveRunner`, `issueGraph`, `issueGraphPorts`, `gitContext`, `product`, `autopilot`, `autopilotPorts`, `metrics`, `metricsPorts`, `accountsCli`, `accountsPorts`, `slots`, `mcpServer`, `contracts`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `renderHelp` | `prefix` (`string[]`), optional `packageRoot` (default parent of `src/`) | Rendered help text (`string`) | `PUBLIC_HELP_TEXT`, `PUBLIC_COMMAND_MANIFEST` | None |
| `runPdd` | `argv` (`string[]`), optional `dependencies` | `Promise<number>` (exit code; Runtime envelope wraps as `{ exit_code, stdout, stderr }`) | `parseArgv`, `renderHelp`, `renderCompletion`, `readPackageVersion`, `findSkills`, `syncOwnedUserSkills`, `setupSkills`, `setupAgentMcp`, `initProject`, `runStatus`, `runDoctor`, `runCliUpgrade`, `pathDiagnostic`, `formatHostInstallWarnings`, `checkReleaseNotice`, `runDetailedVersion`, `runLocalLint`, `runAdaptiveAiLint`, `runVectorExport`, `runProve`, `runProjectFiles`, `runOwner`, `runUpdateSync`, `runBlindBuild`, `runTargetBoth`, `runIssueGraph`, `gitContext`, `runProduct`, `runAutopilotCommand`, `runMetricsCommand`, `runAccountsCli`, `check`, `lint`, `runTry`, `jobs`, `mcp`, `contracts`, `causeText` | Exit `1`, Exit `2`, Exit `5` |


<details>
<summary>Runtime interface</summary>

```json
{
  "kind": "partial",
  "status": "draft",
  "prose_sha256": "53d00611fd71a27e0ced01584f544ba5e38652ff841fdbfcb090fe03430ff393",
  "entries": [
    {
      "operation": "runPdd",
      "input_schema": {
        "type": "object",
        "properties": {
          "argv": {
            "type": "array",
            "items": {
              "type": "string"
            }
          },
          "cwd": {
            "type": "string"
          },
          "env": {
            "type": "object",
            "properties": {
              "HOME": {
                "type": "string"
              },
              "PATH": {
                "type": "string"
              },
              "CODEX_HOME": {
                "type": "string"
              },
              "CLAUDE_CONFIG_DIR": {
                "type": "string"
              },
              "PDD_RUNTIME_URL": {
                "type": "string"
              }
            },
            "required": [],
            "additionalProperties": false
          },
          "packageRoot": {
            "type": "string"
          }
        },
        "required": [
          "argv"
        ],
        "additionalProperties": false
      },
      "result_schema": {
        "type": "object",
        "properties": {
          "exit_code": {
            "type": "integer"
          },
          "stdout": {
            "type": "string"
          },
          "stderr": {
            "type": "string"
          }
        },
        "required": [
          "exit_code",
          "stdout",
          "stderr"
        ],
        "additionalProperties": false
      },
      "errors": []
    }
  ],
  "calls": [
    {
      "operation": "runDetailedVersion",
      "target": "prompts/cli/interpreter-version.prompt.md",
      "target_operation": "runDetailedVersion",
      "max_calls": 1
    }
  ],
  "resources": [
    {
      "name": "dispatch",
      "kind": "port",
      "access": "write",
      "operations": [
        {
          "name": "prove",
          "access": "write",
          "arguments_schema": {
            "type": "object",
            "properties": {
              "ref": {
                "type": "string"
              },
              "test": {
                "type": "string"
              },
              "expect": {
                "type": "string"
              },
              "cwd": {
                "type": "string"
              },
              "timeoutMinutes": {
                "type": "integer",
                "minimum": 1,
                "maximum": 120
              }
            },
            "required": [
              "ref",
              "test",
              "expect",
              "cwd"
            ],
            "additionalProperties": false
          },
          "result_schema": {
            "type": "object",
            "properties": {
              "exitCode": {
                "type": "integer"
              },
              "message": {
                "type": "string"
              }
            },
            "required": [
              "exitCode",
              "message"
            ],
            "additionalProperties": false
          }
        },
        {
          "name": "requestUptake",
          "access": "write",
          "arguments_schema": {
            "type": "object",
            "properties": {
              "requestId": {
                "type": "string"
              },
              "summary": {
                "type": "string"
              },
              "cwd": {
                "type": "string"
              }
            },
            "required": [
              "requestId",
              "summary",
              "cwd"
            ],
            "additionalProperties": false
          },
          "result_schema": {
            "type": "object",
            "properties": {
              "exitCode": {
                "type": "integer"
              },
              "message": {
                "type": "string"
              }
            },
            "required": [
              "exitCode",
              "message"
            ],
            "additionalProperties": false
          }
        },
        {
          "name": "startRun",
          "access": "write",
          "arguments_schema": {
            "type": "object",
            "properties": {
              "input": {
                "type": "object",
                "properties": {
                  "name": {
                    "type": "string"
                  },
                  "issue": {
                    "type": "string"
                  },
                  "agent": {
                    "type": "string",
                    "enum": [
                      "codex",
                      "claude"
                    ]
                  },
                  "cwd": {
                    "type": "string"
                  },
                  "packageRoot": {
                    "type": "string"
                  },
                  "base": {
                    "type": "string"
                  },
                  "adoptCorpus": {
                    "type": "string"
                  },
                  "draft": {
                    "type": "boolean"
                  },
                  "origin": {
                    "type": "string",
                    "enum": [
                      "manual",
                      "autopilot",
                      "unknown"
                    ]
                  },
                  "decisionId": {
                    "type": "string"
                  },
                  "outcome": {
                    "type": "string",
                    "enum": [
                      "code",
                      "prompt-only"
                    ]
                  }
                },
                "required": [
                  "name",
                  "issue",
                  "agent",
                  "cwd",
                  "packageRoot"
                ],
                "additionalProperties": false
              },
              "env": {
                "type": "object",
                "properties": {
                  "HOME": {
                    "type": "string"
                  },
                  "PATH": {
                    "type": "string"
                  },
                  "CODEX_HOME": {
                    "type": "string"
                  },
                  "CLAUDE_CONFIG_DIR": {
                    "type": "string"
                  }
                },
                "required": [],
                "additionalProperties": false
              }
            },
            "required": [
              "input",
              "env"
            ],
            "additionalProperties": false
          },
          "result_schema": {
            "type": "object",
            "properties": {
              "exitCode": {
                "type": "integer"
              },
              "message": {
                "type": "string"
              }
            },
            "required": [
              "exitCode",
              "message"
            ],
            "additionalProperties": false
          }
        }
      ]
    },
    {
      "name": "agents",
      "kind": "port",
      "access": "write",
      "operations": [
        {
          "name": "checkWorkflowAgents",
          "access": "write",
          "arguments_schema": {
            "type": "object",
            "properties": {
              "cwd": {
                "type": "string"
              },
              "env": {
                "type": "object",
                "properties": {
                  "HOME": {
                    "type": "string"
                  },
                  "PATH": {
                    "type": "string"
                  },
                  "CODEX_HOME": {
                    "type": "string"
                  },
                  "CLAUDE_CONFIG_DIR": {
                    "type": "string"
                  }
                },
                "required": [],
                "additionalProperties": false
              },
              "requested": {
                "type": "string",
                "enum": [
                  "codex",
                  "claude"
                ]
              }
            },
            "required": [
              "cwd",
              "env"
            ],
            "additionalProperties": false
          },
          "result_schema": {
            "type": "object",
            "properties": {
              "ok": {
                "type": "boolean"
              },
              "agent": {
                "oneOf": [
                  {
                    "type": "string",
                    "enum": [
                      "codex",
                      "claude",
                      "gemini",
                      "agy"
                    ]
                  },
                  {
                    "type": "null"
                  }
                ]
              },
              "message": {
                "type": "string"
              },
              "hint": {
                "type": "string"
              }
            },
            "required": [
              "ok",
              "agent",
              "message"
            ],
            "additionalProperties": false
          }
        }
      ]
    },
    {
      "name": "diagnostics",
      "kind": "port",
      "access": "write",
      "operations": [
        {
          "name": "pathDiagnostic",
          "access": "write",
          "arguments_schema": {
            "type": "object",
            "properties": {
              "packageRoot": {
                "type": "string"
              },
              "cwd": {
                "type": "string"
              },
              "env": {
                "type": "object",
                "properties": {
                  "HOME": {
                    "type": "string"
                  },
                  "PATH": {
                    "type": "string"
                  },
                  "CODEX_HOME": {
                    "type": "string"
                  },
                  "CLAUDE_CONFIG_DIR": {
                    "type": "string"
                  }
                },
                "required": [],
                "additionalProperties": false
              },
              "mode": {
                "type": "string",
                "enum": [
                  "setup",
                  "version",
                  "workflow"
                ]
              }
            },
            "required": [
              "packageRoot",
              "cwd",
              "env",
              "mode"
            ],
            "additionalProperties": false
          },
          "result_schema": {
            "type": "object",
            "properties": {
              "lines": {
                "type": "array",
                "items": {
                  "type": "string"
                }
              }
            },
            "required": [
              "lines"
            ],
            "additionalProperties": false
          }
        }
      ]
    },
    {
      "name": "setup",
      "kind": "port",
      "access": "write",
      "operations": [
        {
          "name": "setupSkills",
          "access": "write",
          "arguments_schema": {
            "type": "object",
            "properties": {
              "packageRoot": {
                "type": "string"
              },
              "cwd": {
                "type": "string"
              },
              "home": {
                "type": "string"
              },
              "claudeConfigDir": {
                "type": "string"
              }
            },
            "required": [
              "packageRoot",
              "cwd",
              "home"
            ],
            "additionalProperties": false
          },
          "result_schema": {
            "type": "object",
            "properties": {
              "results": {
                "type": "array",
                "items": {
                  "type": "object",
                  "properties": {
                    "agent": {
                      "type": "string"
                    },
                    "root": {
                      "type": "string"
                    },
                    "found": {
                      "oneOf": [
                        {
                          "type": "string"
                        },
                        {
                          "type": "null"
                        }
                      ]
                    },
                    "stale": {
                      "oneOf": [
                        {
                          "type": "string"
                        },
                        {
                          "type": "null"
                        }
                      ]
                    },
                    "staleSkills": {
                      "type": "array",
                      "items": {
                        "type": "object",
                        "properties": {
                          "name": {
                            "type": "string"
                          },
                          "version": {
                            "oneOf": [
                              {
                                "type": "string"
                              },
                              {
                                "type": "null"
                              }
                            ]
                          },
                          "state": {
                            "type": "string",
                            "enum": [
                              "older",
                              "differs"
                            ]
                          }
                        },
                        "required": [
                          "name",
                          "version",
                          "state"
                        ],
                        "additionalProperties": false
                      }
                    },
                    "installed": {
                      "type": "array",
                      "items": {
                        "type": "string"
                      }
                    },
                    "updated": {
                      "type": "array",
                      "items": {
                        "type": "string"
                      }
                    }
                  },
                  "required": [
                    "agent",
                    "root",
                    "found",
                    "stale",
                    "installed",
                    "updated"
                  ],
                  "additionalProperties": false
                }
              }
            },
            "required": [
              "results"
            ],
            "additionalProperties": false
          }
        },
        {
          "name": "setupProject",
          "access": "write",
          "arguments_schema": {
            "type": "object",
            "properties": {
              "cwd": {
                "type": "string"
              },
              "packageRoot": {
                "type": "string"
              }
            },
            "required": [
              "cwd",
              "packageRoot"
            ],
            "additionalProperties": false
          },
          "result_schema": {
            "type": "object",
            "properties": {
              "file": {
                "type": "string"
              },
              "changed": {
                "type": "boolean"
              }
            },
            "required": [
              "file",
              "changed"
            ],
            "additionalProperties": false
          }
        },
        {
          "name": "setupAgentMcp",
          "access": "write",
          "arguments_schema": {
            "type": "object",
            "properties": {
              "env": {
                "type": "object",
                "properties": {
                  "HOME": {
                    "type": "string"
                  },
                  "PATH": {
                    "type": "string"
                  },
                  "CODEX_HOME": {
                    "type": "string"
                  },
                  "CLAUDE_CONFIG_DIR": {
                    "type": "string"
                  }
                },
                "required": [],
                "additionalProperties": false
              },
              "packageRoot": {
                "type": "string"
              }
            },
            "required": [
              "env",
              "packageRoot"
            ],
            "additionalProperties": false
          },
          "result_schema": {
            "type": "object",
            "properties": {
              "exitCode": {
                "type": "integer"
              }
            },
            "required": [
              "exitCode"
            ],
            "additionalProperties": false
          }
        }
      ]
    },
    {
      "name": "package",
      "kind": "port",
      "access": "read",
      "operations": [
        {
          "name": "readVersion",
          "access": "read",
          "arguments_schema": {
            "type": "object",
            "properties": {
              "packageRoot": {
                "type": "string"
              }
            },
            "required": [
              "packageRoot"
            ],
            "additionalProperties": false
          },
          "result_schema": {
            "type": "object",
            "properties": {
              "ok": {
                "type": "boolean"
              },
              "version": {
                "type": "string"
              }
            },
            "required": [
              "ok",
              "version"
            ],
            "additionalProperties": false
          }
        }
      ]
    },
    {
      "name": "skills",
      "kind": "port",
      "access": "read",
      "operations": [
        {
          "name": "findSkills",
          "access": "read",
          "arguments_schema": {
            "type": "object",
            "properties": {
              "packageRoot": {
                "type": "string"
              },
              "cwd": {
                "type": "string"
              },
              "home": {
                "type": "string"
              },
              "claudeConfigDir": {
                "type": "string"
              },
              "codexHome": {
                "type": "string"
              }
            },
            "required": [
              "packageRoot",
              "cwd",
              "home"
            ],
            "additionalProperties": false
          },
          "result_schema": {
            "type": "object",
            "properties": {
              "results": {
                "type": "array",
                "items": {
                  "type": "object",
                  "properties": {
                    "agent": {
                      "type": "string"
                    },
                    "root": {
                      "type": "string"
                    },
                    "found": {
                      "oneOf": [
                        {
                          "type": "string"
                        },
                        {
                          "type": "null"
                        }
                      ]
                    },
                    "stale": {
                      "oneOf": [
                        {
                          "type": "string"
                        },
                        {
                          "type": "null"
                        }
                      ]
                    },
                    "staleSkills": {
                      "type": "array",
                      "items": {
                        "type": "object",
                        "properties": {
                          "name": {
                            "type": "string"
                          },
                          "version": {
                            "oneOf": [
                              {
                                "type": "string"
                              },
                              {
                                "type": "null"
                              }
                            ]
                          },
                          "state": {
                            "type": "string",
                            "enum": [
                              "older",
                              "differs"
                            ]
                          }
                        },
                        "required": [
                          "name",
                          "version",
                          "state"
                        ],
                        "additionalProperties": false
                      }
                    },
                    "installed": {
                      "type": "array",
                      "items": {
                        "type": "string"
                      }
                    },
                    "updated": {
                      "type": "array",
                      "items": {
                        "type": "string"
                      }
                    }
                  },
                  "required": [
                    "agent",
                    "root",
                    "found",
                    "stale",
                    "installed",
                    "updated"
                  ],
                  "additionalProperties": false
                }
              }
            },
            "required": [
              "results"
            ],
            "additionalProperties": false
          }
        }
      ]
    }
  ],
  "limits": {
    "max_steps": 10,
    "max_model_calls": 12
  },
  "conventions": []
}
```

</details>
