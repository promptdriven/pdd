# Machine setup, skills, MCP registration, and host doctor

Owner: setup

## Entity map

```mermaid
erDiagram
    SkillRoot {
        string path PK "canonical skill root dir"
        string agent "Codex Claude Antigravity"
        string scope "user or project"
        bool plugin_managed "Claude plugin install flag"
    }
    McpRegistration {
        string config_path PK "agent TOML or JSON config"
        string agent "codex claude agy"
        string status "current stale missing custom_preserved"
    }
    RepoInstructionBlock {
        string repo_root PK "canonical git worktree root"
        bool changed "files updated flag"
    }
    InstallState {
        string cli_version PK "installed pdd semver"
        string install_kind "npm volta uv pipx pip cargo standalone"
        string last_synced_version "nullable auto-sync stamp"
    }
    PrerequisiteProbe {
        string git_status "working broken missing"
        bool node_supported "Node.js >= 22.16.0"
        bool gh_authenticated "gh token available"
    }
    SetupPlan {
        bool update_only "silent update mode flag"
    }
    DoctorReport {
        string schema_version "pdd.doctor.v1"
        bool ok "zero actionable issues"
        int exit_code "0 healthy 1 issues 2 usage"
    }
    UninstallPlan {
        bool dry_run "preview without deleting"
    }

    InstallState ||..o{ SkillRoot : "tracks version and roots"
    SetupPlan ||--|| PrerequisiteProbe : "checks prerequisites"
    SetupPlan ||..o{ SkillRoot : "syncs bundled skills"
    SetupPlan ||..o{ McpRegistration : "previews MCP edits"
    SetupPlan ||..o| RepoInstructionBlock : "offers repo init"
    DoctorReport ||--|| PrerequisiteProbe : "reports host probes"
    DoctorReport ||..o{ SkillRoot : "audits skill health"
    DoctorReport ||..o{ McpRegistration : "audits MCP entries"
    UninstallPlan ||..o{ SkillRoot : "selects managed skills"
    UninstallPlan ||..o{ McpRegistration : "strips pdd MCP blocks"
    UninstallPlan ||..o| InstallState : "removes PDD state dir"
```

## Records

### SkillRoot
Writer: prompts/cli/skills-install.prompt.md. One user-level or read-only project-level skill root inspected or synced for bundled `/pdd` and `/autopilot` skills.

| Field | Type | Req | Rules |
|---|---|---|---|
| agent | text | yes | `Codex`, `Claude`, or `Antigravity`. |
| path | text | yes | Canonical dir (`~/.agents/skills`, `~/.codex/skills`, `$CODEX_HOME/skills`, `~/.claude/skills`, `$CLAUDE_CONFIG_DIR/skills`, `~/.gemini/skills`, `~/.gemini/config/skills`, or `--skills-dir`). |
| scope | text | yes | `user` or `project`; project roots are read-only and PDD never copies skills into a repo. |
| install_policy | text | yes | `always`, `if_agent_detected_or_owned`, or `if_owned_only`. |
| managed_skills | array | yes | Bundled skills (`pdd`, `autopilot`) marked with `.pdd-skill.json` or `pdd-skills: VERSION`; non-PDD skills and developer git symlinks stay untouched. |
| retired_skills | array | yes | PDD-managed retired skill folders (`RETIRED_SKILL_NAMES`) and dangling retired symlinks removed on sync. |
| plugin_managed | bool | yes | True when Claude Code `installed_plugins.json` owns the plugin, skipping duplicate copies. |

### McpRegistration
Writer: prompts/cli/agent-mcp-setup.prompt.md. Per-agent stdio MCP server entry exposing Prompt Interpreter `try_*` tools via `pdd mcp`.

| Field | Type | Req | Rules |
|---|---|---|---|
| agent | text | yes | `codex`, `claude`, or `agy`. |
| config_path | text | yes | Target agent config file path. |
| format | text | yes | `toml` for Codex (`[mcp_servers.pdd]`, preserving extra keys) or `json` for Claude and Antigravity. |
| command | text | yes | Executable path or `pdd` command invoking `pdd mcp`. |
| args | array | yes | `["mcp"]`. |
| status | text | yes | `current`, `stale`, `missing`, or `custom_preserved`. |
| tools | array | yes | `try_open`, `try_state`, `try_run`, `try_observe`, `try_check`, `try_save_case`. |

### RepoInstructionBlock
Writer: prompts/cli/project-setup.prompt.md. Four instruction lines shared with machine-wide setup between `<!-- pdd:start -->` and `<!-- pdd:end -->`. The shared block directs agents to run `pdd lint --fix` and `pdd test --no-open` (passing Stories finish Prompt Space when headless; offer `pdd <PROMPT.md|STORY>` when a person is present), fix failing checks and re-run, stop and report if checks still fail or cannot run unless the person explicitly opts out, and help finish access with `pdd request-access --status`, `gh auth login`, and `pdd request-access`. Repository setup leaves the root `.gitignore` alone.

| Field | Type | Req | Rules |
|---|---|---|---|
| repo_root | text | yes | Canonical Git worktree root, or cwd outside Git. |
| target_files | array | yes | `AGENTS.md`, plus `CLAUDE.md` when Claude Code is detected or `CLAUDE.md` exists; regular files inside `repo_root` only. |
| gitattributes_rule | text | yes | `.pdd/cards/** linguist-generated=true eol=lf` and `*.prompt.svg linguist-generated=true eol=lf` appended to `.gitattributes` when their respective generated rules are absent. |
| detected_language | text | no | `rust`, `typescript`, `javascript`, `python`, `go`, `ruby`, or `java`. |
| detected_test_command | text | no | Auto-detected test command (`cargo test`, `npm test`, `pytest`, `go test ./...`). |
| changed | bool | yes | True when any target file or `.gitattributes` was created or updated. |

### GlobalInstructionOutcome
Returned by machine-wide Prompt Space setup for detected agents.

| Field | Type | Req | Rules |
|---|---|---|---|
| updated_files | array | yes | Configured instruction paths that were written, including preserved symlinks whose resolved files were updated. |
| unchanged_files | array | yes | Configured instruction paths already carrying the same block. |
| errors | array | yes | Ordered `{ path, reason, fix }` records for failed files. Each record names the configured instruction path. A failed file is omitted from both success lists. A replacement file is preserved. Setup reports a failure when it detects that the target moved or its contents changed. |

### InstallState
Writer: prompts/cli/install-kind.prompt.md. Machine-level PDD installation metadata under `~/.local/state/pdd/` for once-per-version auto-sync, custom roots, and release cache.

| Field | Type | Req | Rules |
|---|---|---|---|
| cli_version | text | yes | Installed `pdd` semver matching bundled `pdd-skills: VERSION` frontmatter. |
| install_kind | text | yes | `npm`, `volta`, `uv`, `pipx`, `pip`, `cargo`, or `standalone`. |
| package_root | text | yes | Resolved package root or standalone binary directory. |
| custom_skills_dirs | array | yes | Recorded `--skills-dir` paths synced with [SkillRoot](#skillroot) and cleaned on uninstall. |
| last_synced_version | text | no | Semver stamp ensuring auto-sync runs once per version on normal commands (skipped on discovery, `status`, `init`, `--json`). |
| release_cache_checked_at | text | no | RFC 3339 UTC timestamp governing the 24-hour cached npm release notice. |

## Messages

### PrerequisiteProbe
Produced read-only by `pdd setup` and `pdd doctor` to probe local prerequisites and detected agents; never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| git_status | text | yes | `working`, `broken`, or `missing`. |
| git_version | text | no | Detected `git --version` string. |
| node_version | text | no | Detected Node.js semver on `PATH`. |
| node_supported | bool | yes | True when `Node.js >= 22.16.0`. |
| gh_installed | bool | yes | True when `gh` is on `PATH`. |
| gh_authenticated | bool | yes | True when `GH_TOKEN`/`GITHUB_TOKEN` or `gh auth token` succeeds. |
| detected_agents | array | yes | Subset of `codex`, `claude`, `agy` detected on host. |

### SetupPlan
Previewed by `pdd setup [--yes] [--agent LIST] [--prompt-space] [--skills-dir PATH] [--skip-repo]` before writing skills, MCP configs, or repo instructions; never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| prerequisites | object | yes | Embedded [PrerequisiteProbe](#prerequisiteprobe) result. |
| skill_roots | array | yes | Planned [SkillRoot](#skillroot) installs, updates, and retired cleanups. |
| mcp_changes | array | yes | Previewed [McpRegistration](#mcpregistration) diffs; asks `y/N` unless `--yes` (`--yes` answers every machine setup question, never the repository offer). |
| repo_preview | object | no | Previewed [RepoInstructionBlock](#repoinstructionblock) edits; asks `[Y/n]` (Enter accepts, EOF skips) only in interactive Git worktrees outside CI unless `--skip-repo`. |
| update_only | bool | yes | True for internal `pdd setup --update`, refreshing stale skills, stale MCP entries, and stale existing global `<!-- pdd:start -->` blocks while skipping repo setup and never creating new global instruction files. |

### DoctorReport
Returned by read-only `pdd doctor [--json]`; never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| schema_version | text | yes | `pdd.doctor.v1`. |
| runtime_engine | text | no | `"rust"` in compiled CLI output. |
| ok | bool | yes | True when `summary.issues` is `0`. |
| exit_code | integer | yes | `0` healthy, `1` actionable issues, `2` invalid arguments. |
| summary | object | yes | `{ issues, advisories }` counts across `findings` (plus actionable local-proof checklist items when present). |
| checks | object | yes | Structured map holding `{ runtime, git, runtime_client, version_pin, installs, skills, mcp, instructions, gh, cloud_access }` (never flattened to top-level keys on `DoctorReport`; `installs` carries [PathDiagnostic](cli.md#pathdiagnostic) data, `skills` carries [SkillRoot](#skillroot) health entries, `mcp` carries [McpRegistration](#mcpregistration) entries, and `runtime`/`git`/`gh` carry [PrerequisiteProbe](#prerequisiteprobe) checks). `checks.instructions` holds `status` (`ok` or `warn`) and inspected `files` (`scope`, `path`, `status`, `deprecated_refs`, `remediation`). `checks.cloud_access` holds `status` (`ok`, `advisory`, or `warn`), `ready`, `gh_authenticated`, `runtime_url`, `accounts_url`, `accounts_host`, `enrolled_accounts`, `hosts_override` (`null` or `{ path, host, entries: [{ line, address }] }` when an active `/etc/hosts` or Windows `hosts` line overrides `accounts_host`), `reachability` (`{ status: "ok" | "tls_error" | "dns_error" | "timeout" | "network_error" | "skipped", kind?: "certificate" | "timeout" | "dns" | "connection_refused" | "network", message?, next_step? }` from a bounded `<= 1500` ms strict-TLS read-only probe), `advisory` (`text | null`), and `remediation` (`text | null`). Actionable `warn` findings `cloud-accounts-hosts-override`, `cloud-accounts-tls-error`, `cloud-accounts-url-invalid`, and `cloud-runtime-url-invalid` set `exit_code` `1`; non-TLS reachability failure (`cloud-accounts-unreachable`) is an `advisory` naming the failure kind and next step. |
| findings | array | yes | Ordered `{ check?, severity, code, message, path?, remediation? }` items; advisories keep `exit_code` `0`. |
| remediations | array | yes | Deduplicated remediation strings for actionable (`warn`/`error`) findings. |
| next_steps | array | yes | Ordered `{ what, command, note?, ask_first? }` steps a person still needs, in the same order and words as the `pdd setup` `Next` block; `note` is present only when the person must act (open a link, enter a code, agree to the Terms of Service); `ask_first` is `true` only when the person must agree to the `note` before anyone runs `command`, and is absent otherwise; empty when setup is complete. Setup can publish an access status check here even after the global instruction files have been written. |
| checklist | object | no | Present when the repository declares local proof (`needs`, `runtime_parts`, or `proof_clauses`). |

### UninstallPlan
Previewed by `pdd uninstall [--yes] [--dry-run] [--skills-dir PATH]` before removing PDD-managed files; never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| dry_run | bool | yes | Preview only without deleting files when true. |
| skill_targets | array | yes | PDD-managed [SkillRoot](#skillroot) dirs and retired symlinks; never non-PDD skills or git symlinks. |
| mcp_targets | array | yes | [McpRegistration](#mcpregistration) entries to strip while preserving surrounding config. |
| state_dir | text | no | Local PDD state folder from [InstallState](#installstate) to delete. |
| runtime_client_dir | text | no | Managed `@promptdriven/runtime-client` cache dir to delete. |
| shell_blocks | array | yes | Shell profiles (`~/.zshrc`, `~/.bashrc`, `fish/config.fish`) with PDD auto-switch blocks to remove without touching personal `~/.claude` or `~/.codex` data. |
| skipped_warnings | array | yes | Non-PDD or developer paths preserved intentionally. |
