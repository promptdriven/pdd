# Check repository paths in native ownership prose

As a developer documenting a native adapter, I want lint to distinguish owned files from details about the provider, so that I can fix stale declarations without removing useful examples.

## Acceptance criteria

1. **provider-details** With `src/provider.py` and `server/app.rs` present, `pdd lint --fail-on-warning` exits `0` with no findings when its `Own` line also mentions `api.openai.com`, `0.164.0`, `/etc/service/Caddyfile.mcp`, `../outside.rs`, `.app`, `.prompt.md`, `.ui.svg`, `.d.ts`, `pkg.AdapterRequest`, `pkg.provider_bridge`, `threading.Lock`, `pkg.JSON`, `Server#start()`, `@scope/provider`, `!src/provider.py`, and `https://docs.rs`.
2. **plain-text-is-not-checked** Adding missing `src/gone.rs` to that line still exits `0` with no findings, because lint does not look for file names in ordinary text.
3. **explicit-ownership** Declaring `../outside.rs` in frontmatter `owns:` on line `4` produces one `native-only-stale-path` warning naming it. Plain lint exits `0`.
