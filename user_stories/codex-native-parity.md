# Keep pdd codex behavior aligned with native Codex

As a developer running Codex `0.178.0` through `pdd codex`, I want owner solo features, subcommand routing, live refresh hooks, and safe runtime mirrors to match native `codex`, so that connectors, subshells, and reviews work without wrapper friction while shared seats stay isolated.

## Acceptance criteria

1. **owner-solo-features** Launching `pdd codex` on an owned non-rotating seat (`is_owner: true`, `auto_rotate: false`) in an interactive TTY routes to `leased_interactive`, enables `features_apps: true` and `shell_snapshot: true`, keeps user `OPENAI_API_KEY` (`preserve_user_openai_api_key: true`), points `refresh_token_url_override` at `<gateway_base_url>/oauth/token`, prints the seat notice (`suppress_seat_notice: false`), and keeps `mirror_policy` set to non-symlinked SQLite with preserved lock siblings, new user files, and `config.toml` comments.
2. **shared-seat-isolation** Launching `pdd codex --cloud --env prod` on a shared or auto-rotating seat (`is_owner: false`, `auto_rotate: true`) routes to `leased_interactive` and keeps `features_apps: false` while still setting `shell_snapshot: true` and `refresh_token_url_override`.
3. **review-exec-and-colors** Launching `pdd codex -C=/tmp/repo -m=gpt-5.4 review` in a TTY without a user color flag routes to `leased_exec`, suppresses the seat notice (`suppress_seat_notice: true`), and sets `color_mode: "always"` so failover capture preserves terminal colors.
4. **modern-offline-routing** Launching `pdd codex update`, `pdd codex sandbox`, or `pdd codex app` routes to `offline_passthrough` with `refresh_token_url_override: null`, while `pdd codex plugin marketplace list` routes to `offline_config_mirror` and `pdd codex logout` routes to `logout`.
5. **quiet-subcommand-notices** Launching `pdd codex remote-control` or `pdd codex plugin list` in an interactive TTY routes to `leased_interactive` and sets `suppress_seat_notice: true`.

## Rules to check

- Shared or auto-rotating seats must never enable `features_apps: true`, and non-leased routes must return `refresh_token_url_override: null`. Forbidden: symlinking SQLite databases or stripping `config.toml` comments.
