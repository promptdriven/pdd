# Autopilot machine setup and diagnostics

## Domain decisions

- The operator's machine configuration is independent of repository settings. Resolve its path from nonblank, control-free `PDD_MACHINE_CONFIG`, then an absolute `XDG_CONFIG_HOME/pdd/machine.json`, then `HOME/.config/pdd/machine.json`. Resolve a relative `PDD_MACHINE_CONFIG` against home, ignoring a relative XDG value. Resolve a nonempty relative worktree root against the setup directory when saving, and against home when loading an existing configuration. A missing file uses detected laptop defaults. Malformed or unreadable configuration is an error.
- Save validated JSON atomically with private file permissions (0600 on Unix). The boolean `allow_reset_credits` must be false, including when omitted. Refuse true or non-boolean input before any write or agent run.
- Laptop uses fast local checks, two workers, a 15-minute interval, 6 GiB RAM, 15 GiB disk, 60% CPU, low OS priority and daily/per-issue defaults of $25/$8. Dedicated Server uses full local tests, six workers, a five-minute interval, 4 GiB RAM, 25 GiB disk, 85% CPU, normal priority and $150/$15.

## Public contract

- `setup` asks three questions in a terminal: machine profile, AI role choices, and daily safety limit. Accept blank answers for defaults and reject interrupted input without saving. `--yes`, `--json`, or `--profile` selects non-interactive defaults with optional overrides. Roles are intake, builder, reviewer and fast. The role inputs accept CLI, optional model and optional effort. A single signed-in provider can fill every role. Prefer a different signed-in family for review when available.
- Discover executable Claude, Codex, Antigravity and Gemini from PATH. Use their local login status or credential-file hints, never print credentials, and clearly report when none is suitable. Keep missing role defaults unset when no executable is available. Models default to each provider's own default.
- Persist an object with integer `v` (1), string `profile` (laptop/server/custom, vm aliases server), string `test_mode` (fast_local/full_local), integer worker and interval counts (1..16 and 1..1440 minutes), finite numeric RAM (0.25..512 GiB), disk (0.5..4096 GiB) and CPU (10..100 percent), boolean low priority, control-free string worktree root and the locked boolean. Budget contains mode (subscription/api), daily and per-issue USD (1..5000 and 0.5..500), and cooldown (0..1440 minutes). Each role has string cli, model and effort (low/medium/high/xhigh or empty). Metrics includes string timezone, day_start and window.
- `doctor` reports machine config, installed/signed-in CLI hints, GitHub CLI authentication, available RAM/disk and the reset-credit lock. JSON returns each check with name, boolean ok and detail. Text shows the same outcomes. Report a nonzero exit when a check fails. Authentication probes are bounded and read-only.
- Supply validated settings and workflow command availability to the [provider probe](rust-stage-probe.prompt.md). The special doctor probe runs separately from the normal readiness checks.

Start reports the machine check interval in minutes and saves it with runner state. Without a machine file the interval is 15 minutes for a laptop or 5 for a server. The machine low-priority setting applies to provider child processes.
