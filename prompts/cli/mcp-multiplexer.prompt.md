# Native Rust MCP stdio multiplexer

Multiplexes JSON-RPC 2.0 stdio requests in `pdd mcp` so coding agents get both the existing 6 Prompt Space `try_*` tools and 9 native, fast, safe PDD Cloud billing, accounts, and access tools from one server.

Running safe billing and cloud read tools natively in Rust removes Node startup overhead, preserves every existing `try_*` workflow untouched, and enforces a hard security wall so prompt-injected or autonomous agents can never silently spend money, enable off-session auto-reload, or mutate credentials.

**In short**
- Starts when a coding agent (Claude Code, Codex, Antigravity) connects to `pdd mcp` over stdio pipes.
- Limits: exposes exactly 9 native `pdd_*` tools alongside the 6 downstream `try_*` tools; checkout and card-setup tools validate `https://checkout.stripe.com/` fail-closed; Tier 3 mutators (`auto-reload set`, `auto-reload remove-card`, `reserve`, account/credential mutations) are never listed and always rejected with JSON-RPC `-32601`.
- When it says no: invalid params return `-32602`, forbidden or unknown `pdd_*` tools return `-32601` with zero network calls and zero downstream forwarding, and missing tax sourcing or untrusted checkout URLs fail closed without opening or returning untrusted links.

![Inputs, outputs and dependencies of cli/mcp-multiplexer](../../.pdd/cards/cli/mcp-multiplexer.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `list_native_mcp_tools` | `{}` | `{ tools: object[] }` | — | — |
| `handle_mcp_message` | `{ message: object, downstream_tools?: object[], env: object, home: path, token?: text }` | `{ response?: object, forwarded: bool }` | — | `billing.run_billing_command`, `accounts_api.request`, `downstream.forward` |

## External ports

- `accounts_api.request` — takes `{ method: "GET", url: text, token: text }` and executes read-only `GET /v1/accounts` (for `pdd_accounts_list`) and `GET /v1/accounts/request-access` (for `pdd_access_status`) against the validated PDD Cloud origin (`PDD_ACCOUNTS_URL`, else `PDD_CLOUD_URL`, else `https://accounts.promptdriven.ai`) with zero redirects; returns `{ status: int, body: object }`.
- `downstream.forward` — relays `try_*` tool calls and non-native MCP requests to the existing Prompt Interpreter `try` MCP backend (`try_open`, `try_state`, `try_run`, `try_observe`, `try_check`, `try_save_case`).

## Dependencies

- [PDD Cloud Billing CLI](billing.prompt.md)
- [BillingLocation](../../contracts/billing.md#billinglocation)
- [BillingCheckoutResult](../../contracts/billing.md#billingcheckoutresult)
- [McpToolDefinition](../../contracts/billing.md#mcptooldefinition)
- [McpToolCallResult](../../contracts/billing.md#mcptoolcallresult)

</details>

## Checking credits and buying a pack through an agent with Maya

Maya's coding agent connects to `pdd mcp` over stdio. It sends `initialize` and receives `serverInfo.name = "pdd-try"` with `capabilities.tools`. Next it sends `tools/list` and receives the 6 existing Prompt Space `try_*` tools (`try_open`, `try_state`, `try_run`, `try_observe`, `try_check`, `try_save_case`) plus all 9 native `pdd_*` tools (`pdd_billing_status`, `pdd_billing_packs`, `pdd_billing_history`, `pdd_billing_receipt`, `pdd_billing_claim_starter`, `pdd_billing_checkout`, `pdd_billing_setup_card`, `pdd_accounts_list`, `pdd_access_status`). The agent calls `pdd_billing_status` to check her balance, then calls `pdd_billing_checkout` with `pack_id: "starter"` and her California address, receiving a pre-tax/CA SB 122 tax quote and a validated `https://checkout.stripe.com/...` URL for Maya to pay in her browser. When a prompt-injected instruction tries to call `pdd_billing_auto_reload_set` or `pdd_billing_reserve`, the multiplexer refuses with JSON-RPC error `-32601` and makes zero network calls. **Tier 3 money-authority and credential mutators are structurally unreachable over MCP.**

## Native tool catalog and three-tier safety boundary

### `list_native_mcp_tools`

Returns the exact ordered list of 9 native Rust MCP tool definitions exposed by `pdd mcp`.

**Only Tier 1 read-only tools and Tier 2 $0 or human-gated browser-handoff tools appear in the native catalog; Tier 3 mutators are permanently excluded.**

| Tool name | Tier | Purpose | Backend / Guard |
|---|---|---|---|
| `pdd_billing_status` | Tier 1 (Read) | Inspect wallet balances, spend rate, masked auto-reload status, and shared seats | `GET /v2/billing/wallet`; strips secrets and internal knobs |
| `pdd_billing_packs` | Tier 1 (Read) | List active credit packs and custom top-up limits | `GET /v2/billing/wallet` (`packs`, `custom_topup`) |
| `pdd_billing_history` | Tier 1 (Read) | List recent grouped billing activity or raw ledger entries (`limit` `1..200`, optional `raw`) | `GET /v2/billing/wallet?limit=N` |
| `pdd_billing_receipt` | Tier 1 (Read) | Fetch one owner-scoped private payment and tax receipt by `payment_ref` | `GET /v2/billing/receipts/{payment_ref}` |
| `pdd_billing_claim_starter` | Tier 2 ($0) | Claim one-time eligible starter credits | `POST /v2/billing/wallet/starter-grant` |
| `pdd_billing_checkout` | Tier 2 (Browser) | Generate a Stripe Checkout URL + CA SB 122 tax quote for a pack or custom USD/credits top-up | `POST /v2/billing/checkout`; requires valid sourcing or saved location; sends UUID `Idempotency-Key`; validates `https://checkout.stripe.com/`; never opens browser or silent-charges |
| `pdd_billing_setup_card` | Tier 2 ($0 Browser) | Generate a $0 Stripe Setup Checkout URL to save a card | `POST /v2/billing/auto-reload/setup`; validates `https://checkout.stripe.com/`; never enables auto-reload |
| `pdd_accounts_list` | Tier 1 (Read) | List enrolled Cloud Accounts seats and quota summaries | `GET /v1/accounts`; strips all token/credential/auth fields |
| `pdd_access_status` | Tier 1 (Read) | Check Prompt Interpreter waitlist/access status | `GET /v1/accounts/request-access`; never accepts ToS or submits |

Strictly excluded from MCP (never listed, always rejected): `pdd_billing_auto_reload_set`, `pdd_billing_auto_reload_remove_card`, `pdd_billing_reserve`, `pdd_accounts_add`, `pdd_accounts_import`, `pdd_accounts_remove`, `pdd_accounts_pause`, `pdd_accounts_unpause`, `pdd_accounts_share`, `pdd_accounts_unshare`, `pdd_telemetry_delete`, and any ToS-accepting access submission.

## Routing JSON-RPC 2.0 requests over stdio

### `handle_mcp_message`

Routes one parsed JSON-RPC 2.0 message between native Rust handlers and the downstream Prompt Interpreter `try` MCP backend.

**Every `pdd_*` call is handled or refused natively in Rust without touching the downstream `try` backend, while every `try_*` tool call passes through unchanged.**

```mermaid
flowchart TD
  A["Parse JSON-RPC message"] --> B{"Method?"}
  B -- initialize --> Init["Respond or forward with pdd-try serverInfo"]
  B -- "tools/list" --> Merge["Merge downstream try tools with 9 native pdd tools"]
  B -- "tools/call" --> C{"Starts with pdd_?"}
  C -- No --> Fwd["Forward verbatim to downstream try backend"]
  C -- Yes --> D{"In 9-tool allowlist?"}
  D -- No --> Reject["Return -32601 refusal with zero HTTP calls"]
  D -- Yes --> Exec["Run native Rust handler and redact output"]
```

Check these rules from top to bottom:

1. **Notifications** (messages with `method` and no `id`, such as `notifications/initialized`): forward to downstream if active and return `{ forwarded: true }` with no `response`.
2. **`initialize`**: validate `params` is an object with string `protocolVersion`, object `capabilities`, and object `clientInfo` (else return JSON-RPC `-32602`). Preserve `serverInfo.name = "pdd-try"` and `capabilities.tools = {}` (forwarding to downstream when available, or answering natively when downstream is unavailable).
3. **`ping`**: return `{ jsonrpc: "2.0", id, result: {} }`.
4. **`tools/list`**: combine `downstream_tools` (the 6 `try_*` tools when downstream is available, or `[]` if downstream is unavailable) with all 9 tools from `list_native_mcp_tools`, preserving the 6 `try_*` tools first and appending the 9 `pdd_*` tools without duplicates.
5. **`tools/call`**:
   - Validate `params` is an object with string `name` and optional object `arguments` (else return JSON-RPC `-32602`).
   - If `name` is in the 9-tool native allowlist:
     - For the 7 `pdd_billing_*` tools, delegate to `billing.run_billing_command` with `"--json": true`, `"--no-open": true`, `stdin_is_tty: false`, `stdout_is_tty: false`, `env`, `home`, and `token` (never auto-opening a browser from MCP):
       - `pdd_billing_status` → `action: "status"`, `options: { "--json": true }`
       - `pdd_billing_packs` → `action: "packs"`, `options: { "--json": true }`
       - `pdd_billing_history` → `action: "history"`, mapping `limit` → `"--limit"` and `raw` → `"--raw"`
       - `pdd_billing_receipt` → `action: "receipt"`, `args: [payment_ref]`
       - `pdd_billing_claim_starter` → `action: "claim-starter"`, `options: { "--json": true }`
       - `pdd_billing_checkout` → `action: "buy"`, mapping `pack_id` → `args: [pack_id]` (or `usd` → `"--usd"`, `custom_usd_cents` → `"--usd"` as whole dollars, `credits` / `custom_pddc` → `"--credits"`), `country` → `"--country"`, `state` → `"--state"`, `postal_code` or `zip` → `"--zip"`, `city` → `"--city"`, `use` → `"--use"`, `idempotency_key` → `"--idempotency-key"`, plus `"--no-open": true`, `"--json": true` (unwrapping nested `sourcing.first_use_address` into the same location flags when provided)
       - `pdd_billing_setup_card` → `action: "auto-reload"`, `args: ["setup"]`, mapping optional `threshold_pddc` → `"--threshold"`, `amount_pddc` → `"--amount"`, and location flags (`--country`, `--state`, `--zip`, `--city`), plus `"--no-open": true`, `"--json": true`
       - When `billing.run_billing_command` exits `0`, parse its JSON `stdout` into `structuredContent` and return `{ jsonrpc: "2.0", id, result: { content: [{ type: "text", text: redacted_json_text }], structuredContent: redacted_obj } }`. When it exits non-zero, return `{ jsonrpc: "2.0", id, result: { content: [{ type: "text", text: redacted_error_text }], isError: true } }`.
     - For `pdd_accounts_list`: call `accounts_api.request` with exact arguments `{ method: "GET", url: "<endpoint>/v1/accounts" (or "<endpoint>/v1/accounts?refresh=true" when fresh is true), token }`, project strictly secret-free seat summaries (`account_id`, `label`, `provider`, `plan`, `state`, `is_owner`, `owner_login`, `shared`, `provider_email`, `reauth_reason`, `five_hour_left_percent`, `five_hour_used_percent`, `five_hour_reset_at`, `weekly_left_percent`, `weekly_used_percent`, `weekly_reset_at`, `cooling_until`, `limit_reached`, `last_refresh_at`, `interpreter_enabled`, `agy_quota_groups`, `reset_credits_available`) stripping every credential, cookie, OAuth, or raw token field, and return `structuredContent: { ok: true, accounts }` plus `content: [{ type: "text", text }]`.
     - For `pdd_access_status`: call `accounts_api.request` with exact arguments `{ method: "GET", url: "<endpoint>/v1/accounts/request-access", token }` and return `structuredContent: { ok: true, status, requested_at?, reviewed_at?, rejection_reason?, current_terms_version?, github_login? }` plus `content: [{ type: "text", text }]`.
     - On any `accounts_api.request` error or non-2xx status, return `{ jsonrpc: "2.0", id, result: { content: [{ type: "text", text: redacted_error_text }], isError: true } }`, with all bearer tokens and raw payment method IDs redacted.
   - If `name` starts with `"pdd_"` (case-insensitively, including forbidden Tier 3 mutators like `pdd_billing_auto_reload_set`, `pdd_billing_auto_reload_remove_card`, `pdd_billing_reserve`, `pdd_accounts_add`, `pdd_accounts_remove`): do NOT call `accounts_api.request`, `billing.run_billing_command`, or `downstream.forward`; return JSON-RPC error `{ code: -32601, message: "Tool \"<name>\" is not exposed over MCP. Run the corresponding `pdd` CLI command in your terminal instead." }`.
   - Otherwise (all `try_*` tools such as `try_open`, `try_state`, `try_run`, `try_observe`, `try_check`, `try_save_case`): call `downstream.forward` verbatim and return its response.

For example: a `tools/call` for `pdd_billing_auto_reload_set` returns `{ response: { jsonrpc: "2.0", id: 7, error: { code: -32601, message: "..." } }, forwarded: false }` with `0` `accounts_api.request` calls and `0` `downstream.forward` calls, while `tools/call` for `try_open` calls `downstream.forward` once and returns `forwarded: true`.
