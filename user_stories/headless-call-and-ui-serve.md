# Call prompt operations headlessly and serve plain-prose UIs

As a developer running headless Playwright and CI verification scripts, I want `pdd run --call <operation> --json` (and shorthand `pdd <STORY|PROMPT.md> --call <operation> --json`) to invoke a prompt operation cleanly and `pdd run --serve` (and shorthand `pdd --serve`) to serve plain-prose UI prompts on loopback, so that scripts never import private PDD internals or leak hosted session URLs.

## Acceptance criteria

1. **default-call-plan** Calling `plan_headless_call` with target `"place-order"`, operation `"place_order"`, and `json: true` succeeds with `ok: true`, `input_source: "default"`, `exit_code: 0`, and `json: true`.
2. **prompt-and-file-input** Calling `plan_headless_call` with `input_file: "payload.json"`, `prompt: "./prompts/orders.prompt.md"`, `fresh: true`, and `new_session: true` succeeds with `ok: true`, `input_source: "file"`, normalized `prompt: "prompts/orders.prompt.md"`, and `exit_code: 0`.
3. **conflicting-inputs** Passing both `input_json: "{}"` and `stdin: true` fails with `ok: false`, `error_code: "conflicting_input_sources"`, and `exit_code: 2`.
4. **unsafe-prompt-path** Passing `prompt: "../secrets.prompt.md"` fails with `ok: false`, `error_code: "invalid_prompt_path"`, and `exit_code: 2`.
5. **plain-ui-serve-admission** A plain-prose UI target with `has_ui_render: true` and no app map, HTTP routes, or surfaces selects `mode: "plain_ui"`.
6. **delegate-non-plain-ui** A target with named HTTP routes (`has_http_routes: true`) or no UI render/controls selects `mode: "delegate"`.

## Rules to check

- Headless call validation rejects conflicting input sources, unsafe `--prompt` paths, and out-of-range `--max-calls` before touching files or the network. Forbidden: accepting two input sources or path traversal in `--prompt`.
- Plain-prose UI `--serve` never overrides named HTTP routes, Screen app maps, or surface registries. Forbidden: returning `plain_ui` when `has_http_routes`, `has_app_map`, or `has_surfaces` is true.
