# Keep pdd codex behavior aligned with native Codex

As a developer running Codex `0.178.0` through `pdd codex`, I want native apps/connectors, subcommand routing, live refresh hooks, and safe runtime mirrors to match native `codex`, so that connectors, subshells, and reviews work without wrapper friction across both pinned and auto-rotating seats.

## Acceptance criteria

1. **owner-solo-features** Launching `pdd codex` on an owned non-rotating seat (`is_owner: true`, `auto_rotate: false`) in an interactive TTY routes to `leased_interactive`, enables `features_apps: true` and `shell_snapshot: true`, keeps user `OPENAI_API_KEY` (`preserve_user_openai_api_key: true`), points `refresh_token_url_override` at `<gateway_base_url>/oauth/token`, prints the seat notice (`suppress_seat_notice: false`), and keeps `mirror_policy` set to non-symlinked SQLite with preserved lock siblings, new user files, and `config.toml` comments.
2. **auto-rotate-native-features** Launching `pdd codex --cloud --env prod` on an auto-rotating seat (`auto_rotate: true`, whether `is_owner` is `true` or `false`) routes to `leased_interactive` and keeps `features_apps: true`, `shell_snapshot: true`, and `refresh_token_url_override` without stripping native apps/connectors.
3. **review-exec-and-colors** Launching `pdd codex -C=/tmp/repo -m=gpt-5.4 review` in a TTY without a user color flag routes to `leased_exec`, suppresses the seat notice (`suppress_seat_notice: true`), and sets `color_mode: "always"` so failover capture preserves terminal colors.
4. **modern-offline-routing** Launching `pdd codex update`, `pdd codex sandbox`, or `pdd codex app` routes to `offline_passthrough` with `refresh_token_url_override: null` and `features_apps: false`, while `pdd codex plugin marketplace list` routes to `offline_config_mirror` and `pdd codex logout` routes to `logout`.
5. **quiet-subcommand-notices** Launching `pdd codex remote-control` or `pdd codex plugin list` in an interactive TTY routes to `leased_interactive` and sets `suppress_seat_notice: true`.

## Rules to check

- Every leased launch keeps `features_apps: true` regardless of `auto_rotate`, and non-leased routes return `features_apps: false` and `refresh_token_url_override: null`. Forbidden: stripping `features_apps` on leased `auto_rotate: true` seats, symlinking SQLite databases, or stripping `config.toml` comments.
