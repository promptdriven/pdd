# Local PDD command boundary

Defines the public `pdd` command vocabulary, Prompt Interpreter naming rules, skill ownership boundaries, and exit-code conventions across the CLI.

Developers and coding agents depend on stable command names, honest exit codes, and a strict line between user-global skills, repository files, and hosted calls. Without one enforced policy, retired command wording, silent repository writes, or unapproved network calls creep into the CLI.

**In short**
- Starts when CLI boundary verification checks command names, user-facing vocabulary, exit codes, skill locations, and network boundaries.
- Limits: exit codes use fixed slots `0..5`, exactly `2` bundled skills (`/pdd` and `/autopilot`) live only in user skill roots, and local authoring commands make `0` hosted calls.
- When it says no: `check_boundary_policy` returns `compliant: false` along with every violation string.

![Inputs, outputs and dependencies of cli/public-boundary](../../.pdd/cards/cli/public-boundary.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `check_boundary_policy` | [CliConfig](../../contracts/cli.md#cliconfig) | `{ compliant: bool, violations: text[] }` | — | — |

## Dependencies

- [CliConfig](../../contracts/cli.md#cliconfig)
- [CliCommandSpec](../../contracts/cli.md#clicommandspec)
- [SetupPlan](../../contracts/setup.md#setupplan)

</details>

## Reviewing a CLI change with Jordan

Jordan adds a new option to the command catalog and checks the CLI settings with `check_boundary_policy`. The check verifies that every public route belongs to the canonical `pdd` command set, that user-facing help names the `Prompt Interpreter` rather than internal runtime jargon, and that `pdd lint`, `pdd draw`, and `pdd prove` stay strictly offline. It confirms bundled skills write only to user-global agent folders and never into a repository. Because every boundary rule holds, it returns `{ compliant: true, violations: [] }`.

## Command vocabulary, exit codes, and ownership rules

**One catalog governs `pdd` help, argument parsing, and completion, and every user-facing message calls the hosted service the `Prompt Interpreter` (or `PDD interpreter`).**

- Public command set: help (`--help`, `-h`, `help`, `help prompting`, `help all`), `--version` (`-V`), `-VV`, `completion bash|zsh`, `setup`, `init`, `doctor`, `uninstall`, `request-access`, `status`, `owner`, `lint`, `draw`, `test`, `run` (and direct `<PROMPT.md|STORY|.>` execution), `prove`, `vector export`, `update`, `jobs`, `mcp`, `jit`, `accounts`, `codex`, `claude`, `agy`, `autopilot` (lean offline pointer to `/autopilot`, `pdd install herdr`, and `pdd metrics`), `install herdr` (optional Herdr Mission-Control installer), and `metrics`.
- Exit-code convention: `0` success, `1` local check or filesystem failure, `2` invalid CLI syntax or unknown/retired command before any side effect, `3` not proved or unresolved remote state, `4` preflight or contract refusal, and `5` missing authentication or hosted service unavailability. Never echo raw untrusted input.
- Skills versus repository files: ship `2` bundled skills (`skills/pdd/` and `skills/autopilot/`, installed as `/pdd` and `/autopilot`) and clean up retired PDD skill folders. Skills write strictly to user-global agent skill roots (or explicit `--skills-dir`) and never into a user's repository. Local discovery reads never create project files; only explicit `pdd init` (or the separately confirmed interactive repository step in `pdd setup`) writes the 4-line Prompt Space block into `AGENTS.md` or `CLAUDE.md`.
- User-facing vocabulary versus wire identifiers: user-facing help and diagnostics name commands `pdd test`, `pdd lint`, `pdd draw`, `pdd prove`, and `pdd run <PROMPT.md|STORY|.>` (or `pdd <PROMPT.md|STORY|.>`), and never call the hosted service "PDD runtime" or "the runtime". Machine-read wire identifiers retain protocol names (`prompt-runtime.*`, `DEFAULT_RUNTIME_URL`, `PDD_RUNTIME_URL`, `~/.pdd/runtime`, `runtime-check`, `runtime-try`, `/v1/try/...`, `x-pdd-try-*`) for compatibility.
- Credential and network boundary: hosted Prompt Interpreter commands (`test`, `run`, `lint --remote`, `mcp`, and metadata-only `-VV`) authenticate strictly via the user's `gh` token in memory, never writing tokens into files, logs, URLs, or errors. Cloud Accounts commands talk only to PDD Cloud Accounts endpoints. All other local commands (`status`, `owner`, `lint`, `draw`, `prove`, `vector export`, `doctor`, `init`, `autopilot`) make zero hosted calls.

For example: a CLI help string that tells users to call "the runtime" or writes skills inside a repo's `.agents/skills/` fails boundary validation with a clear violation entry.

### `check_boundary_policy`

**Checks a `CliConfig` and CLI surface definition against command vocabulary, naming, exit-code, skill-ownership, and network boundaries, returning `compliant: true` only when zero violations exist.**

It flags any unapproved external network call, repository-side skill write, invalid exit-code mapping, or non-conforming user-facing wording in `violations`.
