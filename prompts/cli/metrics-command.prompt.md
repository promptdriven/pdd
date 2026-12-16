# Universal Autopilot metrics CLI

Runs `pdd metrics` to combine local run ledgers with GitHub pull request and issue history, resolve user and repository defaults, and print multi-window throughput metrics with no hardcoded repositories or pass/fail targets.

Teams want honest visibility into issue pool size, merge conversion, and post-merge regressions across their own timezones and day boundaries. Clear configuration precedence and offline fallback keep `pdd metrics` accurate even when GitHub is unreachable or a repository has no local ledger yet.

**In short**
- Starts when a person runs `pdd metrics` or loads machine-level metrics defaults from `machine.json`.
- Limits: reads up to `5000` local ledger entries per repo; caps GitHub pagination at `15` PR pages, `20` open-issue pages, `20` closed-issue pages, and `5` commit pages.
- When it says no: exits `2` on invalid flags, bad `machine.json` (`invalid_machine_config`), conflicting options (`invalid_options`), or no repository (`no_repository`); exits `1` when all data sources fail (`sources_unavailable`).

![Inputs, outputs and dependencies of cli/metrics-command](../../.pdd/cards/cli/metrics-command.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `resolve_machine_metrics_config_path` | `env`, `home` | `string` | — | — |
| `load_machine_metrics_config` | `env`, `home` | `{ metrics, path, exists }` | `invalid_machine_config` | `resolve_machine_metrics_config_path`, `fs.read_file` |
| `run_metrics_command` | `options`, `cwd`, `env` | `{ exit_code, stdout, stderr, report? }` | `invalid_options`, `no_repository`, `sources_unavailable` | `load_machine_metrics_config`, `workflow.load`, `git.exec`, `ledger.read`, `github.api`, `metrics-model.resolve_time_window`, `metrics-model.calculate_metrics_report`, `metrics-model.format_metrics_text`, `metrics-model.format_metrics_markdown`, `usage-telemetry.run_usage_command` |

## External ports

- `fs.read_file`
- `git.exec`
- `workflow.load`
- `ledger.read`
- `github.api`
- `clock.now`

## Dependencies

- [CliConfig](../../contracts/cli.md#cliconfig)
- [CliOutput](../../contracts/cli.md#clioutput)
- [Autopilot metrics model](metrics-model.prompt.md)
- [Runtime usage telemetry summary](usage-telemetry.prompt.md)

</details>

## One metrics report from start to end

Maya runs `pdd metrics --tz America/New_York --days 7` inside her checkout of `acme/shop`. The command loads her optional `~/.config/pdd/machine.json` and the repo's optional `WORKFLOW.md`, gives her `--tz` and `--days 7` flags top precedence, and resolves `acme/shop` from `git remote origin`. It reads up to 5,000 entries from the local ledger read-only and fetches recent PRs, issues, and revert commits from GitHub. It prints a 7-day daily table to `stdout` with empty `stderr` and exits `0`.

## Machine config and defaults

### `resolve_machine_metrics_config_path`

Finds the machine-level metrics config path without touching disk. **It checks `PDD_MACHINE_CONFIG`, then `<XDG_CONFIG_HOME>/pdd/machine.json`, and finally `<HOME>/.config/pdd/machine.json`.**

For example: when `PDD_MACHINE_CONFIG` is unset and `XDG_CONFIG_HOME` is `/Users/maya/.config`, the path is `/Users/maya/.config/pdd/machine.json`.

### `load_machine_metrics_config`

Reads `machine.json` safely, ignoring absent files and refusing symlinks cleanly without crashing. **Only supported keys inside `metrics` (`timezone`, `day_start`, `window`, `days`, `weeks`, `by`, `scope`, `repos`) are validated; unrelated top-level keys are ignored.**

It says no when:

- `machine.json` is malformed or any key inside `metrics` holds an invalid value → `invalid_machine_config` (exit `2`)

For example: `machine.json` sets `"metrics": { "day_start": "25:00" }`. `load_machine_metrics_config` refuses with `invalid_machine_config` and exit `2`.

## Collecting and rendering metrics

### `run_metrics_command`

Resolves target repositories and layered settings, gathers local ledger and GitHub data, calculates the report, and prints a plain terminal table, Markdown (`--markdown`), or indented `pdd.metrics.v1` JSON (`--json`). When `--runtime` is passed, it delegates directly to the offline hosted batch telemetry summary (`pdd.usage.v1`, the same rollup as `pdd usage`) without calling GitHub. **CLI flags beat `WORKFLOW.md`, which beats `machine.json`, which beats built-in defaults, and conflicting selectors in the same layer stop with exit `2`.**

Repository resolution works in this order:

1. Explicit repeatable or comma-separated `--repo OWNER/REPO` arguments, validated as legal GitHub names and deduplicated case-insensitively in first-seen order.
2. Current Git checkout's `origin` remote when `--repo` is omitted.
3. Validated `metrics.repos` from `machine.json`.

Optional `WORKFLOW.md` defaults fail open when absent or outside a Git checkout. Settings resolve across these five layers from highest to lowest priority:

| Setting | Priority order (highest to lowest) |
|---|---|
| Timezone | `--tz`, `WORKFLOW.md` `metrics.timezone`, `machine.json` `metrics.timezone`, system timezone, `UTC` |
| Day start | `--day-start`, `WORKFLOW.md` `metrics.day_start`, `machine.json` `metrics.day_start`, `00:00` |
| Group by | `--by`, CLI range inference (`week` for `--weeks` or `<N>w`, `day` for `--days`, `today`, `yesterday`, `<N>h`, or `<N>d`), `WORKFLOW.md` `metrics.by`, `machine.json` `metrics.by`, default |
| Range | explicit CLI (`--since`/`--until`, `--window`, `--days`, `--weeks`), `WORKFLOW.md`, `machine.json`, default (`4w` weekly, `7d` daily) |
| Scope | `--scope`, `WORKFLOW.md` `metrics.scope`, `machine.json` `metrics.scope`, `autopilot` |

Data collection stays strictly read-only:

- Local ledger: when `<state_root>/ledger/<short_hash(repo.to_lowercase())>.jsonl` exists as a regular non-symlink file, read up to `5000` entries and set `ledger_available: true`. Never write to the ledger.
- GitHub API (skipped when `--offline` is set):
  - Paginate GraphQL `pullRequests` (`UPDATED_AT DESC`, up to `15` pages, stopping early once `updatedAt` is earlier than `since_ms`), including `closingIssuesReferences` and `REOPENED_EVENT` items for regression checks.
  - Paginate GraphQL `openIssues` (up to `20` pages) and `closedIssues` since `since_iso` (up to `20` pages) for exact historical `Pool` and current `open_issues`, recording a concise warning if a page cap is reached while `hasNextPage` is still `true`.
  - Fall back to REST `GET repos/<owner>/<repo>/pulls?state=all&sort=updated&direction=desc&per_page=100` when GraphQL is unavailable (leaving `issues: null` so `Pool` renders `-`).
  - When at least one merged matched PR exists, paginate `GET repos/<owner>/<repo>/commits?since=<since_iso>&per_page=100` (up to `5` pages) for revert detection, failing open if commits are unavailable.
- Offline and partial failure handling: under `--offline`, synthesize PR records from local ledger `pr_number` ticks with `issues: null`. When GitHub fails on a repo that has a local ledger, degrade gracefully with `sources.github = 'unavailable'` and a concise warning.

Exit codes and refusals:

- clean report written to `stdout` with empty `stderr` (passing `--details` to text and Markdown formatters) → exit `0`
- mutually exclusive flags (`--json` with `--markdown`), conflicting range selectors, or invalid option values → `invalid_options` (exit `2`)
- no `--repo`, no `origin` remote, and no `metrics.repos` in `machine.json` → `no_repository` (exit `2`)
- GitHub fails and no local ledger exists for any requested repository → `sources_unavailable` (exit `1`, with actionable `stderr` mentioning `gh auth login` or `--offline`)

For example: Maya runs `pdd metrics --repo acme/shop` on an airplane with no network. Because `acme/shop` has a local ledger of 420 ticks, the report still succeeds with exit `0`, sets `sources.github = 'unavailable'`, and prints a short warning instead of crashing.
