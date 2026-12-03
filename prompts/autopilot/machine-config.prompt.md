# Autopilot machine configuration, setup wizard, and doctor

Own `src/autopilot/machine-config.mjs`. It manages the per-machine Autopilot configuration layer at `~/.config/pdd/machine.json` (strictly separate from optional repo `WORKFLOW.md`), auto-detects installed AI CLIs, runs the 3-question `pdd autopilot setup` wizard, and executes the read-only `pdd autopilot doctor` health check.

## Domain decisions

- **Strict two-layer precedence.** Machine safety limits (`max_parallel_workers`, `min_free_ram_gb`, `min_free_disk_gb`, `max_cpu_pct`, `os_low_priority`, `daily_ai_budget_usd`, `per_issue_budget_usd`, `allow_reset_credits`) live in `~/.config/pdd/machine.json` (or `$PDD_MACHINE_CONFIG` / `$XDG_CONFIG_HOME/pdd/machine.json`). Repository `WORKFLOW.md` never overrides or relaxes machine safety limits.
- **Two human-friendly profiles (zero "VM" jargon for laptop users).**
  - `laptop` (default): `test_mode: "fast_local"`, `max_parallel_workers: 2`, `check_interval_minutes: 15`, `min_free_ram_gb: 6`, `min_free_disk_gb: 15`, `max_cpu_pct: 60`, `os_low_priority: true`, `daily_ai_budget_usd: 25`, `per_issue_budget_usd: 8`.
  - `server`: `test_mode: "full_local"`, `max_parallel_workers: 6`, `check_interval_minutes: 5`, `min_free_ram_gb: 4`, `min_free_disk_gb: 25`, `max_cpu_pct: 85`, `os_low_priority: false`, `daily_ai_budget_usd: 150`, `per_issue_budget_usd: 15`.
  - Legacy profile string `"vm"` normalizes silently to `"server"` on load; `"custom"` preserves explicit overrides.
- **Auto-detected CLIs and per-role user control.** `detectInstalledClis({ env, fs })` probes PATH and real credential artifacts (e.g., `.claude/.credentials.json`, `.claude.json` containing `oauthAccount`/`primaryApiKey` — never onboarding-only metadata, `.codex/auth.json`, `.gemini/antigravity-cli/antigravity-oauth-token` / `auth.json` / `oauth_creds.json`, `.gemini/oauth_creds.json`, or provider API key env vars) for `claude`, `codex`, `agy`, and `gemini`, returning detected executables and families (`anthropic`, `openai`, `google`). Default role routing maps `intake`, `builder`, `reviewer`, and `fast` (`{ cli, model, effort }`) preferring signed-in CLIs with cross-family reviewer preference when two or more signed-in families exist, while allowing the user to customize CLI, model, and effort for every role.
- **Budget mode and unconditional reset-credit lock.** Supports `budget.mode` of `"subscription"` (quota cooldowns with `cooldown_minutes`) or `"api"` (`daily_usd` and `per_issue_usd` caps). `allow_reset_credits` is unconditionally locked to `false`: validation rejects `allow_reset_credits: true` fail-closed and defaults always write `false`.
- **3-question setup wizard (`runMachineSetup`).** Supports non-interactive flags (`--profile laptop|server`, `--interval`, `--workers`, `--budget-mode`, `--daily-usd`, `--worktree-root`, `--yes`) or interactive 3-question prompts (1. Laptop vs Dedicated Server; 2. AI CLI/role confirmation; 3. Daily safety limit). Writes `~/.config/pdd/machine.json` atomically (`0o600`) without touching repo files.
- **Read-only doctor (`runAutopilotDoctor`).** Checks machine config validity, installed CLIs, `gh auth status` authentication state, live RAM/disk/CPU headroom, and reset-credit lock without modifying files.

## Public contract

- `MACHINE_PROFILES`: frozen `laptop` and `server` presets.
- `resolveMachineConfigPath({ env, home } = {})`: returns resolved config path (honoring `PDD_MACHINE_CONFIG`, then `XDG_CONFIG_HOME`, then `~/.config/pdd/machine.json`).
- `detectInstalledClis({ env, fs } = {})`: returns `{ detected: Array<{ name, family, binPath, loggedInHint }>, byName }`.
- `defaultMachineConfig({ profile = 'laptop', detectedClis = [], env } = {})`: returns validated frozen config object.
- `validateMachineConfig(raw)`: returns normalized frozen config or throws `Error` with `code: 'invalid_machine_config'`.
- `loadMachineConfig({ env, fs, home, path } = {})`: returns `{ config, path, exists, source: 'file' | 'default' }`.
- `saveMachineConfig(config, { env, fs, home, path } = {})`: validates and atomically writes `0o600` JSON; returns `{ path, config }`.
- `runMachineSetup({ flags, env, fs, home, stdin, stdout, askFn } = {})`: runs wizard or applies flags, saves config, returns `{ path, config, detectedClis, summary }`.
- `runAutopilotDoctor({ cwd, env, fs, home, readResources, execFn } = {})`: returns `{ ok, checks, machineConfigPath, profile, detectedClis, summary }`.

## Dependencies

- [Secret redaction](secret-redaction.prompt.md) for safe diagnostics.
