# Expose safe billing and cloud tools alongside Try tools in pdd mcp

As a developer using a coding agent connected to `pdd mcp`, I want the server to keep all 6 Prompt Space `try_*` tools intact while natively serving safe read-only and browser-gated billing, accounts, and access tools, so that my agent can check credits and generate Stripe Checkout links without ever silently charging my card or touching credentials.

## Acceptance criteria

1. **tools-list-merges-try-and-safe-pdd-tools** `tools/list` returns all 6 existing `try_*` tools plus all 9 native `pdd_*` tools (`pdd_billing_status`, `pdd_billing_packs`, `pdd_billing_history`, `pdd_billing_receipt`, `pdd_billing_claim_starter`, `pdd_billing_checkout`, `pdd_billing_setup_card`, `pdd_accounts_list`, `pdd_access_status`) and omits Tier 3 mutators.
2. **billing-checkout-browser-handoff** `tools/call` for `pdd_billing_checkout` returns a pre-tax/CA SB 122 tax quote and a validated `https://checkout.stripe.com/...` URL without opening a browser; missing sourcing location fails closed with `isError: true` and zero HTTP calls.
3. **accounts-and-access-secret-free** `tools/call` for `pdd_accounts_list` returns seat summaries while stripping all OAuth tokens and credentials; `tools/call` for `pdd_access_status` returns waitlist status read-only.
4. **try-tools-forward-unchanged** `tools/call` for `try_open` forwards verbatim to the downstream Prompt Interpreter backend and returns its response unchanged.
5. **tier3-mutators-rejected** `tools/call` for `pdd_billing_auto_reload_set` or `pdd_billing_reserve` fails with JSON-RPC error `-32601`, makes zero HTTP calls, and never forwards to downstream.

## Rules to check

- Tier 3 off-session money authority and credential mutators are never listed or callable in `pdd mcp`. Forbidden: forwarding any `pdd_*` call to `downstream.forward` or calling `accounts_api.request` for rejected mutator names.
- Secret values in upstream payloads (`oauth_token`, `claude_oauth_token`, `gho_...`, `pm_...`) never leak into MCP tool responses. Forbidden: returning raw token strings in `content` or `structuredContent`.
