# Check repository paths in native ownership prose

As a developer documenting a native adapter, I want lint to distinguish owned files from details about the provider, so that I can fix stale declarations without removing useful examples.

## Acceptance criteria

1. **provider-details** With `src/provider.py` present, `pdd lint --fail-on-warning` exits `0` with no findings when its `Own` line also mentions `api.openai.com`, `0.164.0`, `/etc/service/Caddyfile.mcp`, `../outside.rs`, `.app`, `.prompt.md`, `.ui.svg`, `.d.ts`, `pkg.AdapterRequest`, `pkg.provider_bridge`, `threading.Lock`, `pkg.JSON`, and `https://docs.rs`.
2. **missing-file** Adding missing `src/gone.rs` to that line produces exactly one `native-only-stale-path` warning naming it on line `7` and fails the zero-warning limit with exit `1`.
3. **explicit-ownership** Declaring `../outside.rs` in frontmatter `owns:` on line `4` produces one `native-only-stale-path` warning naming it. Plain lint exits `0`.
