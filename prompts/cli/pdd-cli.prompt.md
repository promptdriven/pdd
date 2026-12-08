# Local authoring-kit CLI

Own `src/pdd-cli.mjs`; export `renderHelp(prefix, packageRoot)` (packageRoot defaults to this package's root) and `runPdd(argv, dependencies)`. Help, ordinary version, completion, and local inspection operate using public local files only. Focused command/family help (`pdd <command> --help`) renders only the matching manifest forms and descriptions without the root footer, wrapping command forms (preserving balanced nested brackets such as `[--diff [BASE]]` and breaking overlong `|`-delimited enums cleanly) and descriptions to at most 80 columns. pdd prints no guide text: help names the installed skill and guide files and gives a short summary ([Learn PDD](command-catalog.prompt.md#learn-pdd)); the agent loads `/pdd` and its references on demand. Parse with `parseArgv` from the required argument-parser contract before reading skills; unsupported input gets a finite stderr diagnostic/exit2 and no private fallback.

Use the package-root metadata version. For the catalog's ordinary version route, print only that version followed by one newline, without the package name or any prefix. Then call [skills install](skills-install.prompt.md) `findSkills` with the same arguments as setup (plus `codexHome` when `CODEX_HOME` is set), and for each agent result whose `stale` is `'older'` or whose `staleSkills` includes an older skill print the stale line below to stderr. Then call [cached release notice](release-notice.prompt.md) `checkReleaseNotice` with `packageRoot` (or injected `releaseNotice` with `releaseNoticePorts`) and print any returned update line to stderr; on interactive non-help, non-completion, non-JSON routes (`stderr.isTTY === true` or injected `releaseNotice`, excluding `setup`, `init`, `status`, `lint`, `prove`, and `update`), emit the 24-hour cached notice on stderr after command completion without changing stdout or exit code. A failure of either check prints nothing and never changes the exit code. Preserve stdout for successful values and stderr for errors. The machine stage of `setup` never performs repository initialization, probes coding-agent logins, or asks Autopilot questions. The [setup flow below](#setup-init-status-and-update) owns the separate repository stage. For the machine stage, first it runs a non-blocking `gh auth token` check and prints a sign-in status/hint line; next it calls [skills install](skills-install.prompt.md) `setupSkills({packageRoot, cwd, home, claudeConfigDir, env, codexHome, skillsDir})` with `home` from `env.HOME` (else `os.homedir()`) and `CLAUDE_CONFIG_DIR`. For each agent result it prints plugin-managed skip lines (and any cleaned retired skills or cleanup error) when `pluginManaged` is true, `Updated N PDD skills in ROOT: NAMES` when it updated copies, then, when found, `PDD skills found in FOLDER`, or when `stale` is set the stale line `PDD skills in FOLDER are older than pdd VERSION. DETAILS. For copies installed by pdd in user folders, run: pdd setup. For other copies, run: npx skills add promptdriven/pdd -g -a codex -a claude-code -y` (`differ from the skills of pdd VERSION` for `'differs'`; VERSION from the package metadata; leave out ` -g` when FOLDER is `<cwd>/.agents/skills`, `<cwd>/.codex/skills` or `<cwd>/.claude/skills`). `DETAILS` names every affected skill and its installed version from `staleSkills`. Omit ` DETAILS.` when there are no details. Print `npx skills add`, never `npx skills update`. Else `Installed N PDD skills to ROOT: NAMES` when it copied any. NAMES are the skill folder names, joined by `, `, in the order of `PDD_SKILL_NAMES`. Use `skill` instead of `skills` when N is 1. An agent error prints `pdd setup: the PDD skills could not be installed in ROOT (REASON).` to stderr. Next it calls [agent MCP setup](agent-mcp-setup.prompt.md) `setupAgentMcp` with `{ yes, interactive }`. Each part runs even when the other fails; exit 1 if any part failed, else 0. Explicit per-repository setup is `pdd init`. See the [init contract below](#setup-init-status-and-update). Discovery and machine-output routes never write skills; normal CLI commands sync existing marker-owned user skill folders once per CLI version, and `pdd update` updates a global npm or Volta `@promptdriven/pdd` installation and its user skills via [CLI update](cli-update.prompt.md). pdd runs Autopilot subcommands through [Autopilot CLI and ledger](../autopilot/cli-and-ledger.prompt.md); `product start` creates or reuses the scoped run issue and prints a `/pdd` handoff prompt. Keep imports and injection defaults self-contained, with no private transport/backend dependency.

For setup and version reporting, use [PATH diagnostics](path-diagnostic.prompt.md). Print the returned lines to stderr. Setup uses the full report; `--version` uses its conflict-only mode while stdout remains exactly the package version and newline. Other commands, help and invalid syntax do not discover or probe PATH. A diagnostic failure must not prevent the requested command. No installer script is part of this package; setup is the supported install check.

For a `CommandInputError`, print its message once to stderr, leave stdout empty
and return its exitCode (2). Every line written to stdout or stderr ends with
one newline. Preserve other commands and their existing dispatch and effects.

A [removed name](argument-parser.prompt.md#removed-names) (`check`, `try`, `simulate`, `sim`, `workflow`, `approve`, `graph`, `autopilot graph`, `contracts`, `product contracts`, `files`) is a `CommandInputError`, so pdd prints its one line and runs nothing: no help, PATH probe, skill check, sign-in, file read or interpreter call.

## Detailed version dispatch

The catalog owns version syntax. Ordinary version retains every existing stdout,
PATH and stale-skill behavior, with no token or network access. For admitted
`version-detailed`, read the same package-root version first, then call
[detailed version](interpreter-version.prompt.md) operation `runDetailedVersion`
exactly once with `{version,env}`. Pass the invocation env unchanged; the helper owns its address-port projection
and passes the full native environment to its credential process.
Write the returned stdout/stderr unchanged and return its exit_code. This route
runs no PATH diagnostic, skill discovery, setup or workflow. If package metadata
cannot be read, retain the ordinary unreadable-version stderr/exit1 and do not
call the helper. A helper import/call failure prints the helper's unknown result
for the already read local version and exits 0, with no raw exception text.

The existing dependencies object may additionally inject `readPackageVersion`,
`findSkills`, `interpreterVersion` (module) and `interpreterVersionPorts`.
`readPackageVersion({packageRoot})` defaults to the existing local package.json
read and returns `{ok,version}`, with false/empty version on unreadable, malformed
or missing version metadata. The CLI still rejects a blank/nonstring version.
Runtime `package.readVersion` binds that callback. Runtime `skills.findSkills`
binds the existing read-only discovery callback, wrapping its array as `{results}`
with the same result rows as setupSkills. It is called only on ordinary version.
All existing interface declarations and transport defaults remain in force.

## Setup, init, status, and update

- **Lazy loading:** `src/pdd-cli.mjs` keeps startup fast by dynamically importing command implementations per route (`runtime-seam.mjs`, `project-setup.mjs`, `skills-install.mjs`, `agent-mcp-setup.mjs`, `path-diagnostic.mjs`, `completion.mjs`, `setup/cli-update.mjs`, `core/status.mjs`, etc.) and reading shared helpers (`causeText`, `gitContext`, `PACKAGE_ROOT`, `resolvePddStateBase`) from `src/shared/*`. `pdd --help` and `pdd --version` never import `runtime-seam.mjs`.
- **`setup [--yes] [--skills-dir PATH] [--skip-repo]` (with hidden internal `--update`):**
  - Machine setup runs independently of repository setup. After the machine stage, the CLI offers to initialize the enclosing Git worktree only if stdin and stdout are terminals, `CI` is unset or empty, and neither `--skip-repo` nor `--update` is present. Package installation, non-interactive setup, CI setup, update-only setup, and setup outside Git do not perform repository initialization. Use explicit `pdd init` for unattended repository initialization.
  - Use the [project setup](project-setup.prompt.md) plan to show the repository root and exactly the files that init would change, with repo-relative paths and a Create or Update label. Omit the offer when there are no changes. Show the preview and flush the `Apply repository setup? [Y/n]` prompt before reading a reply. Enter, `y`, or `yes` (ignoring case and surrounding whitespace) accepts. Other replies and EOF skip repository initialization. A preview, terminal I/O, or apply error reports the cause and exits 1 without discarding machine setup results. `--yes` applies only to MCP registration and never answers the repository question.
  - Non-blocking `gh` status check (skipped when `--update` is passed): clearly distinguish `gh` signed in (`GitHub CLI (gh) sign-in detected (for promptdriven.ai).`), `gh` not installed (`GitHub CLI (gh) is not installed — install it from https://cli.github.com and run \`gh auth login\` (needed for live previews; continuing setup).`), and `gh` installed but not signed in (`GitHub CLI (gh) is not signed in — run \`gh auth login\` (needed for live previews; continuing setup).`). Never blocks exit 0 and never claims a live network check.
  - Calls [skills install](skills-install.prompt.md) `setupSkills({ packageRoot, cwd, home, claudeConfigDir, env, codexHome, skillsDir })`: installs/syncs bundled skills into user global roots (`~/.agents/skills`, `~/.claude/skills` unless Claude plugin is installed, and `~/.gemini/config/skills` when Antigravity is detected), or targets ONLY `skillsDir` when `--skills-dir PATH` is provided. Shortens paths under `$HOME` to `~/...` via `shortenHomePath` in status output lines. Prints `Removed retired PDD skills from <displayRoot>: <summary>` for **every** agent whose retired skills/symlinks were removed (not only `pluginManaged`), listing all names when `<= 3` removed or `<first>, <second>, +<rest> more (<total> total)` when `> 3` to avoid multi-line wrapping walls. In `--update` mode, omits idle `PDD skills found in ...` and `Done!` chatter when nothing changed, and runs read-only `findSkills` after sync so any remaining project-local, secondary, or plugin-adjacent stale/retired skills are surfaced honestly.
  - Calls [agent MCP setup](agent-mcp-setup.prompt.md) `setupAgentMcp({ env, packageRoot }, { stdin, stdout, stderr, confirm, interactive, yes, updateOnly: update })`: `--yes` prints the compact MCP summary and applies registrations without prompting; `--update` silently refreshes only already-registered stale PDD MCP entries without prompting or touching unregistered agents; without `--yes`/`--update` in a non-interactive terminal, MCP registration is skipped safely; in a TTY without `--yes`/`--update`, shows a compact 1-line-per-agent `~/` summary and prompts `[y/N/d]` where `d` expands exact per-agent JSON/TOML diffs before confirming.
  - Deduplicates PATH-conflict warnings (skipped when `--update` is passed): emit `formatHostInstallWarnings` (or injected `hostInstallWarnings`) once when competing installs or login-shell splits exist, and fall back to `pathDiagnostic({ mode: 'setup' })` only when `formatHostInstallWarnings` returns no warnings (or when a test explicitly injects `pathDiagnostic`) so `pdd setup` never prints both conflict reports on the same run.
  - On exit `0` when `!update`, prints the 4-agent closing message: `Done! Start a new chat in any repo and type /pdd (Claude Code, Antigravity, or Gemini) or $pdd (Codex).`
  - Skips post-command automatic skill sync and release-notice network checks.
- **Ordinary `--version` retired-skill warning:** alongside `stale` warnings from `findSkills`, emit a clear `stderr` warning whenever `result.retiredSkills` is non-empty (naming the folder and retired skill names, advising `pdd setup` for user folders).
- **`doctor [--json]` (read-only host health check):**
  - Dispatches directly to [Host doctor](doctor.prompt.md) `runDoctor({ cwd, env, packageRoot, json }, { stdout, stderr, ...doctorPorts })` (or injected `doctor`).
  - Strictly read-only: skips post-command automatic skill sync, release-notice checks, and top-level `pathDiagnostic`.
  - Exits `0` when healthy, `1` when actionable host issues are found, or `2` on invalid arguments.
- **`init` (per-repo):**
  - Calls [project setup](project-setup.prompt.md) `init_project_with_env(cwd, env)` to upsert the canonical four-line Prompt Space first block in `AGENTS.md` (and `CLAUDE.md` when Claude Code is detected or `CLAUDE.md` already exists, deduplicating `CLAUDE.md -> AGENTS.md` symlinks), detect language/test command, and never edit root `.gitignore`. Prints repo-relative file paths (`AGENTS.md`, not raw `/private/tmp/...`), prints a calm 1-line warning when `result.inGit === false` (`Note: this folder is not a Git repository. Run \`git init\` before using other pdd commands.`), prints detected stack/test command and 4-agent next step, and exits 0 (or prints error to stderr and exits 1).
  - Skips post-command automatic skill sync and release-notice network checks.
- **`status [PATH...] [--files] [--changed] [--from RANGE] [--branch] [--all] [--check] [--json]` (offline repo overview, files list, and changed-code check):**
  - Calls [repo status](status.prompt.md) `runStatus({ cwd, paths, files, changed, from, branch, all, check, json }, { stdout, stderr })`. Zero network or AI calls; skips skill sync and release-notice checks.
- **`update`:**
  - The hidden `upgrade` alias uses exactly the same parser plan and dispatch. `pdd upgrade --help` prints the canonical `pdd update` help and exits 0 without invoking the updater.
  - The hidden flag `--main` runs nothing: it writes the one-line `cargo install --locked --git https://github.com/promptdriven/pdd pdd-cli pdd-accounts` build hint to stderr and exits 2.
  - Dispatches directly to [CLI update](cli-update.prompt.md) `runCliUpdate({ cwd, env, packageRoot }, ports)` with zero Autopilot imports.
- **Release-notice exclusions:** skip the cached release-notice check on discovery, `--json`, `test --files` (including `--affected --files`), `setup`, `doctor`, `init`, and `status` routes.

## Authoring

Read the entire [Prompting guide](../../skills/pdd/references/prompting.md) before authoring prompts or Stories. Follow [public alpha boundary](public-boundary.prompt.md) for native authoring/generation scope and shared local command policy. Runtime parsing/forwarding receives no guide input; applicable concrete validation and route facts remain with the required parser/catalog contracts.

Dispatch default `lint` offline (`pdd lint [TARGET...] [--diff [BASE]] [--json]`) — as well as the 1-release silent alias `pdd lint --local` — directly to `src/core/lint/run-local-lint.mjs` (`runLocalLint`) with 0 AI calls, 0 network calls, and 0 writes. Forward `--ai` (and hidden `--ai-emit-pack`, `--ai-emit-verify`, `--ai-apply`) to [Adaptive AI lint](ai-lint.prompt.md) `runAdaptiveAiLint` (accepting `--diff`, `--base`, `--provider` and alias `--agent`, hidden `--model`, `--json`, `--timeout`; refusing conflicting `--remote`/`--local`/`--max-calls` or `--provider`/`--agent`/`--model` without `--ai` (or on `pdd test` without `--blind-build`) with exit 2). Forward hidden `--remote` to [Runtime seam](runtime-seam.prompt.md) `lint` (rejecting `--remote --diff` with exit 2). Remove legacy `--codex`, `--issue`, `--emit-v1`, `--write`, and `--bind-criteria` from `pdd lint` (`--bind-criteria` remains available on `pdd test --bind-criteria` so `pdd lint` stays 100% read-only). Dispatch `vector-export` offline directly to [Formal-to-Vector Short JSON export](vector-export.prompt.md) `runVectorExport` (0 AI calls, 0 network calls; skips skill sync and release notice). Dispatch `prove` directly to [Stateless proof](prove.prompt.md) `runProve`.

The native (Rust) CLI dispatches `pdd lint --graph [--no-git] [--json]` before any other lint routing; see [Architecture graph](arch-graph.prompt.md). It refuses targets and any option other than `--no-git` and `--json` with exit `2` and `pdd lint --graph prints the graph of the whole repository, so it takes no targets. It accepts only --no-git and --json.` The JS fallback does not build the graph: it refuses `--graph` with exit `2` and `pdd lint --graph needs the native pdd. Run it again without PDD_USE_JS=1.`

Dispatch `file-owner` to `runOwner({cwd,paths,json}, {stdout,stderr})` from the
file owner module, with the PATH operands and json from --json. Return its exit
code. This local route imports no Runtime client, reads no token and installs no
skills.

## Dependencies

- [Compiled Story checker](compiled-test.prompt.md): required native generation and verification context for code-target dispatch.
- [Adaptive AI prompt and Story lint engine](ai-lint.prompt.md): required native generation and verification context for `pdd lint --ai` and hidden host-plumbing dispatch.
- [Blind build](blind-build.prompt.md): required native generation and verification context for blind-build dispatch.
- [Repo hygiene and offline PDD lint](repo-hygiene-lint.prompt.md): required native generation and verification context for default-on deterministic structural error rules and `pdd.json` `"lint"` error-severity rule enforcement.
- [Formal-to-Vector Short JSON export](vector-export.prompt.md): required native generation and verification context for offline `pdd vector export` dispatch.
- [Detailed version](interpreter-version.prompt.md): required generation, runtime and verification context for the single detailed-version call and result.
- [Repo status](status.prompt.md): required generation, runtime and verification context for offline `pdd status` (including `--files` and `--changed [--check]`).
- [CLI update](cli-update.prompt.md): required generation, runtime and verification context for `pdd update`.
- [PDD to Runtime seam](runtime-seam.prompt.md#public-contract): required generation and verification context for Runtime command and reader dispatch (`check`, `lint`, `runTry`, `jobs`, `mcp`, and `causeText`).
- [File owner lookup](file-owner.prompt.md): required generation/verification/testing context for the read-only owner command and its exits.
- [Stateless proof](prove.prompt.md): required generation and verification context for `pdd prove` dispatch.
- [Autopilot CLI and ledger](../autopilot/cli-and-ledger.prompt.md): required native context for Autopilot subcommand dispatch (`start`, `stop`, `status`, `tick`, `cluster`, `investigate`, `eject`).
- [Universal Autopilot metrics CLI](metrics-command.prompt.md): required native context for `pdd metrics` dispatch.
- [Command catalog](command-catalog.prompt.md): required authoring/generation/runtime/verification/testing context for route facts, complete help entries and `PUBLIC_HELP_TEXT` heading, closing, Learn PDD and prompting topic templates. This module renders the common help wrapper and forwards parsed values; it does not own a second help table.
- [Argument parser](argument-parser.prompt.md) is required for authoring,
  generation, runtime, verification and testing: it owns command validation and
  exact input-error messages. The CLI owns only their stream and exit handling.
- [Skills install](skills-install.prompt.md), [CLI update](cli-update.prompt.md), [Host doctor](doctor.prompt.md), [project setup](project-setup.prompt.md), [agent MCP setup](agent-mcp-setup.prompt.md), [PATH diagnostics](path-diagnostic.prompt.md), and [cached release notice](release-notice.prompt.md): required authoring/generation/runtime/verification/testing context for laptop `pdd setup`, read-only `pdd doctor [--json]`, per-repo `pdd init`, automatic post-update sync of marker-owned user skill folders, `pdd update` dispatch, their streams and consent, optional PATH reporting, and the 24-hour cached CLI update notice.

Native integration uses the public APIs linked in the route sections below. Runtime bindings cover only the declared operations and supplied replies; unrelated command effects remain native.

## Autopilot dispatch

For the 7 Autopilot catalog dispositions (`autopilot-start`, `autopilot-stop`, `autopilot-status`, `autopilot-tick`, `autopilot-cluster`, `autopilot-investigate`, `autopilot-eject`), lazily import [Autopilot CLI and ledger](../autopilot/cli-and-ledger.prompt.md) (`autopilot ?? await import('./autopilot/cli-and-ledger.mjs')`) and call `runAutopilotCommand({ subcommand: plan.local.slice(10), args: [...plan.operands], flags: { ...plan.options }, cwd, env, deps: autopilotPorts })`. Support optional `dependencies.autopilot` and `dependencies.autopilotPorts` for tests, keeping `src/autopilot/cli-and-ledger.mjs` lazily imported only when an Autopilot route runs (never for `--help`, `--version`, or completion). Validate that `exitCode` is an integer in `0..255`, write any non-empty `stdout` or `stderr` with one trailing newline, and return `exitCode`. An invalid reply or exception prints one finite stderr line (`Autopilot failed.` plus `reason(error)`) and returns `1`. Skip post-command skill sync and cached release notices on all 7 `autopilot-*` routes.

For `metrics` (`pdd metrics`), lazily import [Universal Autopilot metrics CLI](metrics-command.prompt.md) (`metrics ?? await import('./cli/metrics-command.mjs')`) and call `runMetricsCommand({ options: { ...plan.options }, cwd, env, deps: metricsPorts })`. Support optional `dependencies.metrics` and `dependencies.metricsPorts` for tests. Validate `exitCode` in `0..255`, write non-empty `stdout`/`stderr` with one trailing newline, and return `exitCode` (on invalid reply or unexpected throw, print `Metrics failed.` plus `reason(error)` to stderr and return `1`). Skip post-command skill sync and cached release notices on `metrics`.

## Product commands

For product-status, product-next and product-start dynamically import
[Product](product.prompt.md). Resolve the invoking cwd with the shared
`gitContext(cwd, ports)` from run records; tests may
inject this callback as `dependencies.gitContext`. Pass its `toplevel` as cwd to
`runProduct({command, run, noRun, agent, json, cwd, packageRoot, ...}, ports)`
with the parsed command and options, forwarding `through` only when `--through`
is supplied and `base` only when `--base` is supplied. A missing repository
context or resolution error is
one finite stderr diagnostic and exit 1, before any GitHub or runtime mutation.
Tests may inject the product module and its ports. Print its returned message once to stdout on
exitCode 0, stderr otherwise; return that exitCode. A missing export, malformed
reply or thrown error is one finite diagnostic and exit 1. No PATH probes,
authentication or runtime-client import belongs to these routes.

## Help contract

The required [catalog help text](command-catalog.prompt.md#help-text) owns the heading, usage line, quick-start lines, grouped summaries, `advancedGroup` (`pdd help all`), focused-help note, `focusedCommandHelp` everyday help templates, Learn PDD lines and prompting lines. Root help (`pdd`, `pdd --help`, `pdd -h`, `pdd -help`, `pdd help`, `pdd help --help`) prints the heading, one empty line, `usageLine`, one empty line, `Quick start:` followed by `quickStartLines`, one empty line, each `{title, lines}` group from `PUBLIC_HELP_TEXT.groups` separated by one empty line, one empty line, and the concise `focusedHelpLines` footer (without dumping local package paths or Autopilot merge-policy paragraphs). `pdd help all` and `pdd --help --all` also include `PUBLIC_HELP_TEXT.advancedGroup` (`vector export`, `mcp`, `jobs`, `completion`, `-VV`) and any `hiddenForms` under `Compatibility options (--all):`. `pdd WORDS --help` (and bare `pdd product`) returns the catalog's concise `focusedCommandHelp[WORDS]` template when present and `--all` is not requested; otherwise (`--all`, or commands without a concise override) it prints the heading, one empty line, and the complete matching `PUBLIC_COMMAND_MANIFEST` entries (or all forms of the direct Prompt Interpreter `try` route when `helpPrefix` is `['.']`), plus any `hiddenForms` declared on matching routes when `--all` is set (`all: true` / `showAll: true`), wrapped within 80 columns, with no root footer. A removed name (`check`, `try`, `simulate`, `sim`, `workflow`, `approve`, `graph`, `autopilot graph`, `contracts`, `product contracts`, `files`) gets no help, also with a help flag or after `help`. Print each scoped help entry cleanly.

Render `pdd help prompting` from the catalog's heading, one empty line, prompting lines, one empty line and the two path lines. Substitute `PACKAGE_ROOT` with the absolute `packageRoot` of `runPdd`, defaulting to the parent folder of `src/`, never cwd or the person's repo. Read no file to print the paths. Help is exit 0, writes nothing to stderr and is local, with no runner, network or auth effects.

## Help forms

The required [command catalog](command-catalog.prompt.md#help-forms) owns every route form, description, and order. Render its complete selected help entries. The catalog also owns the Learn PDD lines and prompting topic text. This dispatcher owns only the common wrapper, package-root path substitution and route-prefix filtering above. Do not keep a separate exact help table here.

## Local jobs

For `runtime-jobs`, dynamically import the [Runtime seam](runtime-seam.prompt.md) (or an injected slots module for native tests, calling `jobs` or `runJobs`), pass the injected env/stdout/stderr to `jobs` and return its exit code. No repository, gh, fetch, skill discovery, PATH probing or workflow runner is needed. Parsing remains catalog-owned. A listing failure prints one finite cause and returns5.

## Runtime commands

For the `runtime-check` and `runtime-try` plans, validate owner-local command flag usage fail-closed with exit 2 before importing runtime modules: refuse `--command-manifest` or `--allow-live-writes` without `--live-local`, refuse `--live-local` without a non-blank `--command-manifest` path, refuse `--live-local` combined with incompatible `test` modes (`--target`, `--ports`, `--read`, `--retry`, `--retry-unresolved`, `--reconcile`, `--reconcile-stale`, `--files`, `--explain-bindings`, `--app-map`, `--screen`, `--drawing`, `--look`, `--bind-criteria`, `--affected`, `--journeys`, `--lf`, `--cache-clear`, `--request`, `--blind-build`, `--builds`, `--agent`, `--resume`) or incompatible direct-run modes (`--product`, `--parts`, `--journey`, `--stop`, `--save-last`, `--no-wait`, `--agent`, `--cli`, `--shell`, `--serve`, `--data`, `--show-data`, `--quiet`, `-q`), and refuse standalone `.prompt.md` or `app-map.json` operands with `--live-local`. Refuse `--ports` when neither `--target code` nor `--target both` is set. For `pdd test --target code` accept `--json`, `--verbose`, `--ports`, and Story selections; for `pdd test --target both` accept `--fresh`, `--max-calls`, `--timeout`, `--json`, `--verbose`, `--ports`, and Story selections; for `pdd test --blind-build` pass an optional parent-process Cloud seat lease adapter (`acquireAgentSeat`) that acquires a managed Codex/Claude Cloud seat when active and strips GitHub tokens before spawning child builders; for hosted `pdd test` and direct runs pass `--verbose` directly to `@promptdriven/runtime-client` (with `--details` preserved when requested). For `version-detailed` (`-VV`), pass `verbose: plan.options['--verbose'] === true` and `json: plan.options['--json'] === true` to `runDetailedVersion`.

## Progress and unexpected errors

An unexpected error in a runtime or local route keeps its fixed safe line and adds `Reason: <cleaned first line of the error>` (the [cause helper](runtime-seam.prompt.md)), so the person sees what really failed.

## Try MCP transport and registration

For local `mcp`, when no test `mcpServer` is injected and both `stdin.isTTY` and `stdout.isTTY` are true, print a concise 2-line stderr message explaining that `pdd mcp` speaks JSON-RPC over stdio for coding agents and advising `pdd setup`, leave stdout empty, and return exit 2 so interactive terminals never hang. Otherwise dynamically import the [Runtime seam](runtime-seam.prompt.md) and return `mcp({cwd, env}, {stdin, stdout, stderr})` (or `mcp` / `runMcp` on an injected `mcpServer` for tests). This route performs no PATH diagnostics, skill checks or stdout chatter; stdout belongs exclusively to MCP. A startup error prints one finite cause to stderr and returns 1.

After setup's existing skills action, dynamically import [agent MCP setup](agent-mcp-setup.prompt.md) and await `setupAgentMcp({env, packageRoot}, {stdin, stdout, stderr, confirm, interactive, yes})`. Combine its failure with the existing exit status; preserve the earlier actions even if registration is declined or fails. Accept stdin (default process.stdin) and optional confirm as ports. MCP consent covers only registration. Repository consent follows the separate setup rule above.

The `runPdd` entry observes the existing public module function in
`src/pdd-cli.mjs`: supply argv and capture its stdout/stderr ports and returned
exit code as the result fields below. This transport does not change that
function's signature. Invalid syntax is resolved locally before any dependency
with external effects is invoked; no runtime resource is called for that path.

Optional fields in the existing `dependencies` object may inject `setupSkills`, `setupProject`, `initProject`, `projectStatus`, `setupAgentMcp`, `cliUpdate`, `doctor`, `doctorPorts`, `hostInstallWarnings`, `localLint`, `proveRunner`, and `pathDiagnostic` functions. Defaults remain the public package modules; these are dependency substitutions, not argv options or new operations.

<details>
<summary>Runtime interface</summary>

```json
{
  "kind": "partial",
  "status": "draft",
  "prose_sha256": "3a6d3074ef75e32fbe72a4bfcc3c5efa9f6a44c20d6a9a5e1bbe69310cb549ac",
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

Route `pdd test --target code` to the local compiled Story checker without contacting the interpreter. Reject other test options except `--json` for this route.

Route `pdd test --blind-build` (before the `--target code` route) to [Blind build](blind-build.prompt.md) `runBlindBuild({root: cwd, words, builds, agent, timeout, resume, json}, {stdout, stderr, env})` without contacting the interpreter, with `--builds` (default 1), `--agent`, `--timeout` (default 30), `--resume`, `--json`, and optional `--target code`. Reject any other test option (including any `--target` value other than `code`) with exit 2, reject Story selections, `--builds` or `--agent` together with `--resume` with exit 2, and reject `--builds`, `--agent` or `--resume` on `pdd test` without `--blind-build` with exit 2 before contacting the interpreter.

Route `pdd test --target both` to [Both targets](target-both.prompt.md) `runTargetBoth({root: cwd, words, options, json}, {stdout, stderr, env})`. Reject test options other than `--fresh`, `--max-calls`, `--timeout` and `--json` for this route with exit 2, before any run.

Dispatch local `tool` plans before PDD skill sync and release notices. Call the existing [Codex wrapper](pdd-codex.prompt.md) or [Claude wrapper](pdd-claude.prompt.md) with the intact tail, CLI streams, working directory and environment in subcommand mode, and return the wrapper exit code. The agy route uses the native PDD binary with the same arguments and inherited terminal. When JavaScript is serving the CLI, report the reason native PDD is unavailable and the matching recovery guidance via the shared native launcher, and exit 1. Never run a personal tool as a fallback for native agy.

Dispatch local `accounts` by dynamically importing [Cloud accounts CLI](accounts-cli.prompt.md) (`accountsCli ?? await import('./accounts-cli.mjs')`) and calling `runAccountsCli({commandId: plan.commandId, operands: [...plan.operands], options: {...plan.options}, cwd, env, stdin, stdout}, accountsPorts)`. Terminal formatting follows the selected stdout stream. When `result.message` is non-empty, write it to `stdout` on exit 0 or `stderr` otherwise; keep `stdout` silent when `result.message === ''` (such as `pdd accounts sync --quiet`).

Before command dispatch on normal CLI invocations (excluding `help`, `version`, `version-detailed`, `completion`, `file-owner`, `status`, `init`, `mcp`, `setup`, `doctor`, `update`, `autopilot-start`, `autopilot-stop`, `autopilot-status`, `autopilot-tick`, `autopilot-cluster`, `autopilot-investigate`, `autopilot-eject`, `accounts` with `--quiet`, and any command with `--json` in `plan.options` or `argv`), call [skills install](skills-install.prompt.md) `syncOwnedUserSkills({packageRoot, home: env.HOME || homedir(), claudeConfigDir: env.CLAUDE_CONFIG_DIR, codexHome: env.CODEX_HOME, stateRoot: env.PDD_STATE_DIR, env})` (or injected `syncOwnedUserSkills`) fail-open (#3424). When `updated.length > 0` and `stderr?.isTTY === true`, write `Updated PDD skills to VERSION (FOLDERS).` to `stderr`. Dispatch local `update` by dynamically importing [CLI update](cli-update.prompt.md) (`cliUpdate ?? await import('./setup/cli-update.mjs')`) and calling `runCliUpdate({env, stdout, stderr, packageRoot, home: env.HOME || homedir(), cwd}, cliUpdatePorts)`; return its `exitCode` without running the post-command release notice.
