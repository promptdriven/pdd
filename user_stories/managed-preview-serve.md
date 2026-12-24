# Managed preview host modes and surface selection on serve

As a developer hosting multi-surface or MCP-App prompts through `pdd <PROMPT.md|STORY|.> --serve`, I want `--host-mode <mcp-app|web|embed>` and `--surfaces <CSV>` to bypass plain-prose UI auto-selection, forward validated trusted host pins and admitted surfaces, and fail closed before startup on missing pins, unsupported client versions, omitted capabilities, mismatched audiences, or ambiguous selections, so that excluded surfaces never leak and preview runs never silently fall back to ordinary web or plain-UI mode.

## Acceptance criteria

1. **bypass-plain-ui** `classify_plain_ui_serve` returns `mode: "delegate"` whenever `has_host_mode` or `has_explicit_surfaces` is `true`, even when the prompt has `has_ui_render: true` and no app map or HTTP routes.
2. **mcp-app-single-admitted** `plan_managed_serve` with `serve: true`, `host_mode: "mcp-app"`, `surfaces_csv: "player"`, `client_version: "2.6.2"`, `supports_mcp_app_preview: true`, `supports_interactive_mcp_app: true`, and a trusted host config containing admitted `player` and excluded `admin` views returns `ok: true`, `delegate_plain_ui: true`, `admitted_surfaces: ["player"]`, exact `mcp_app_pins`, and `exit_code: 0`.
3. **web-and-embed-multi-surface** `plan_managed_serve` accepts `host_mode: "embed"` when `supports_embed_host_mode: true` with valid `frameAncestors` and multi-surface CSV `"player,viewer"` (producing `surface_profile.mode: "embed"` and `admitted_surfaces: ["player", "viewer"]`, omitting `mcp_app_pins`), refuses `embed` with `error_code: "missing_embed_capability"` and `exit_code: 5` when `supports_embed_host_mode` is absent or `false`, and accepts `host_mode: "web"` while refusing excluded `"admin"` with `error_code: "surface_not_admitted"` and `exit_code: 2`.
4. **flag-and-csv-refusals** `plan_managed_serve` rejects missing `--serve` (`error_code: "serve_required"`), invalid `host_mode: "bogus"` (`error_code: "invalid_host_mode"`), and blank or option-shaped CSV items `"player,"` (`error_code: "invalid_surfaces"`), each with `ok: false`, `delegate_plain_ui: true`, and `exit_code: 2`.
5. **version-and-capability-refusals** `plan_managed_serve` fails closed with `exit_code: 5` on unsupported client version `"2.5.9"` (`error_code: "unsupported_runtime_client_version"`) or omitted `supports_mcp_app_preview` / `supports_interactive_mcp_app` (`error_code: "missing_mcp_app_capability"`).
6. **pin-audience-ambiguity-refusals** `plan_managed_serve` fails closed with `exit_code: 2` on missing pin or unpinned CLI surface (`error_code: "missing_pin"`), mismatched audience (`error_code: "mismatched_audience"`), pin-vs-view conflict or ambiguous multi-surface selection under `mcp-app` (`error_code: "ambiguous_selection"`), and `--serve-token` under `mcp-app` (`error_code: "isolated_listener_required"`).

## Rules to check

- Managed `--serve` options never activate plain-prose UI or fall back silently to ordinary web. Forbidden: returning `mode: "plain_ui"` when `has_host_mode` or `has_explicit_surfaces` is `true`, or returning `ok: true` when a pin, capability marker, version, audience, or selection check fails.
- Excluded views such as `admin` are never admitted in `admitted_surfaces` or `mcp_app_pins`. Forbidden: exposing `admin` when `admitted: false`.

```pdd-boundary
prompts/cli/runtime-seam.prompt.md
```
