# Harden Codex and Claude CLI wrappers against credential leakage and override bypass

As a developer launching Codex or Claude through `pdd`, I want unsafe config overrides rejected before leasing, ambient tokens and proxy or CA variables stripped from Claude children and merged settings, pinned Claude runtime folders cleaned on logout, and Claude OAuth tokens redacted from output, so that personal credentials and gateway isolation stay protected.

## Acceptance criteria

1. **codex-forbidden-config** `pdd codex` rejects forbidden `-c` and `--config` overrides before `--` (including `openai_base_url`, `model_providers.openai.base_url`, `shell_environment_policy.exclude`, `profiles.evil={model_provider="evil"}`, and malformed TOML key paths) with `forbidden_config_override`, while allowing safe `-c model="o3"` overrides and any `-c` tokens after `--`.
2. **claude-env-sanitization** `build_claude_child_env` removes `PDD_*`, ambient Anthropic auth and routing vars, GitHub tokens (`GH_TOKEN`, `GITHUB_TOKEN`, `GH_ENTERPRISE_TOKEN`), proxy vars (`HTTP_PROXY`, `http_proxy`, `HTTPS_PROXY`, `NO_PROXY`), and custom CA or TLS bypass vars (`NODE_EXTRA_CA_CERTS`, `SSL_CERT_FILE`, `NODE_TLS_REJECT_UNAUTHORIZED`) from both `child_env` and `merged_settings.env`, while preserving safe caller vars (`PATH`, `HOME`, `SAFE_USER_FLAG`) and gateway `env`.
3. **claude-logout-pin-sweep** `logout_claude_runtime` releases the shared lease and every user-owned non-symlink `pdd-claude-pin-*` directory, removes their files and directories, and skips symlinked or foreign-owned pinned directories without releasing or unlinking skipped paths.
4. **claude-token-redaction** `redactSecrets` scrubs short and long Anthropic/Claude OAuth tokens (`sk-ant-oat01-short1`, `sk-ant-api03-AnotherTokenValue_99`) while keeping surrounding plain text intact.

## What must not change

- Personal `~/.codex/auth.json` and `~/.claude/settings.json` stay untouched, and safe Codex `-c` overrides or tokens after `--` keep working.

## Rules to check

- Forbidden Codex `-c`/`--config` overrides before `--` always fail closed with `forbidden_config_override`.
- `build_claude_child_env` never leaks stripped GitHub, proxy, CA/TLS, or `PDD_*` keys into `child_env` or `merged_settings.env`.
- `logout_claude_runtime` never follows symlinks or deletes foreign-owned pinned directories.
- `redactSecrets` scrubs short and long `sk-ant-oat` and `sk-ant-` tokens cleanly.
