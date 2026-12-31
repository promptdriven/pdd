# PDD Cloud Billing CLI

Manages PDD Cloud credit wallets, credit packs, ledger history, one-time starter grants, CA SB 122 tax-sourced Stripe Checkout links, private tax receipts, auto-reload settings, and Share-to-Earn seat reserves from `pdd billing`.

Keeping purchases strictly browser-gated through validated Stripe Checkout links and requiring explicit confirmation for off-session auto-reload stops autonomous agents, typos, or spoofed redirect URLs from silently charging a person's card or leaking secrets.

**In short**
- Starts when a person runs `pdd billing [status|history|packs|claim-starter|buy|receipt|auto-reload|reserve]` or when `pdd mcp` invokes a safe Tier 1 or Tier 2 billing operation.
- Limits: history `limit` is clamped to `1..200`, seat `reserve` accepts whole integers `1..99` (warning below `30`), custom top-ups use whole USD dollars (`$5..$100`), checkout URLs require exact `https://checkout.stripe.com/` with zero credentials, and saved `~/.pdd/billing-location.json` uses mode `0600` refusing symlinks.
- When it says no: missing sourcing location in non-TTY/MCP, invalid reserve bounds, unconfirmed auto-reload mutations, or non-Stripe checkout URLs fail closed with zero silent charges and zero leaked tokens.

![Inputs, outputs and dependencies of cli/billing](../../.pdd/cards/cli/billing.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `validate_billing_sourcing` | `{ country?: text, state?: text, postal_code?: text, city?: text, use?: text }` | `{ valid: bool, sourcing?: object, jurisdiction?: text, is_california: bool, missing_fields?: text[], error?: text }` | — | — |
| `validate_stripe_checkout_url` | `{ url?: text }` | `{ valid: bool, url?: text, error?: text }` | — | — |
| `run_billing_command` | `{ action: text, args?: text[], options?: object, env: object, home: path, stdin_is_tty?: bool, stdout_is_tty?: bool, confirmation_reply?: text, token?: text }` | `{ exit_code: int, stdout: text, stderr: text }` | — | `cloud.request`, `fs.read`, `fs.write`, `browser.open`, `ids.uuid` |

## External ports

- `cloud.request` — sends authenticated HTTP requests (`GET`, `POST`, `PUT`, `DELETE`) with `Authorization: Bearer <token>`, optional `Idempotency-Key`, and zero redirects to the validated PDD Cloud origin (`PDD_ACCOUNTS_URL`, else `PDD_CLOUD_URL`, else `https://accounts.promptdriven.ai`).
- `fs.read` — reads `~/.pdd/billing-location.json` and detects symlinks.
- `fs.write` — writes `~/.pdd/billing-location.json` atomically with mode `0600` after refusing symlinks.
- `browser.open` — opens a validated `https://checkout.stripe.com/...` URL in the user's browser unless `--no-open` is passed.
- `ids.uuid` — generates a fresh UUID v4 `Idempotency-Key` when the caller omits one.

## Dependencies

- [BillingLocation](../../contracts/billing.md#billinglocation)
- [BillingTaxQuote](../../contracts/billing.md#billingtaxquote)
- [BillingCheckoutResult](../../contracts/billing.md#billingcheckoutresult)
- [BillingWalletSummary](../../contracts/billing.md#billingwalletsummary)
- [BillingReceipt](../../contracts/billing.md#billingreceipt)

</details>

## Checking credits and buying a pack with Maya

Maya runs `pdd billing` in her terminal. The CLI calls `GET /v2/billing/wallet` with her `gh` bearer token, displays her spendable balance (`12,000` credits across gift, earned, and purchased buckets), auto-reload state (`off`), and exits `0`. Next she runs `pdd billing buy starter --country US --state CA --zip 94105 --no-open`. The CLI validates her California sourcing address, generates a fresh UUID `Idempotency-Key`, calls `POST /v2/billing/checkout`, verifies the returned `checkout_url` uses `https://checkout.stripe.com/`, prints the pre-tax price, California tax quote, gross total, and checkout URL without opening a browser, and exits `0`. After paying in her browser, she runs `pdd billing receipt pi_test_123` to view her itemized tax receipt. **Every checkout and card-setup flow hands off to a verified `https://checkout.stripe.com/` link and never silently charges a card.**

## Validating tax sourcing and Stripe checkout links

### `validate_billing_sourcing`

Normalizes and validates a CA SB 122 first-use billing location into the exact `sourcing.first_use_address` payload expected by `POST /v2/billing/checkout` and `PUT /v2/billing/auto-reload`.

**A missing or malformed country, US state, or US ZIP code fails closed with exact missing field names and never guesses a jurisdiction.**

```mermaid
flowchart TD
  A["Trim and uppercase country"] --> B{"Valid 2-letter ISO code?"}
  B -- No --> ErrCountry["Invalid: require country"]
  B -- Yes --> C{"Is country US?"}
  C -- No --> NonUs["Valid non-US address"]
  C -- Yes --> D{"Valid US state and ZIP?"}
  D -- No --> ErrUs["Invalid: list missing state or postal_code"]
  D -- Yes --> UsOk["Valid US address with CA flag"]
```

Check these rules from top to bottom:

1. Trim and uppercase `country`. If it is missing or does not match `^[A-Z]{2}$`, return `{ valid: false, is_california: false, missing_fields: ["country"], error: "Enter a valid 2-letter country code (e.g. US, GB, CA)." }`.
2. Normalize `use`: when omitted or blank, default to `"personal"`; accept only `"personal"` or `"business"` (any other value returns `{ valid: false, is_california: false, missing_fields: ["use"], error: "Choose personal or business for --use." }`).
3. When `country` is `"US"`:
   - Trim and uppercase `state`. It must be one of the 50 US states or `"DC"`.
   - Trim `postal_code`. It must match `^\d{5}(?:-\d{4})?$`.
   - If `state` or `postal_code` is missing or invalid, list every missing/invalid field in `missing_fields` (`"state"`, `"postal_code"`) and return `valid: false` with a plain-English error naming the missing fields.
   - Otherwise return `{ valid: true, is_california: state == "CA", jurisdiction: "US-<state>", sourcing: { first_use_address: { country: "US", state, postal_code, city? } } }`.
4. When `country` is not `"US"`:
   - Trim optional `city` (max `100` chars) and optional `postal_code` (max `32` chars).
   - Return `{ valid: true, is_california: false, jurisdiction: country, sourcing: { first_use_address: { country, city?, postal_code? } } }`.

For example: `{ country: "us", state: "ca", postal_code: "94105" }` returns `{ valid: true, is_california: true, jurisdiction: "US-CA", sourcing: { first_use_address: { country: "US", state: "CA", postal_code: "94105" } } }`, while `{ country: "US" }` returns `{ valid: false, is_california: false, missing_fields: ["state", "postal_code"], ... }`.

### `validate_stripe_checkout_url`

Validates every Stripe Checkout or Setup URL returned by PDD Cloud before displaying or opening it.

**Only `https://checkout.stripe.com/...` URLs with zero embedded credentials and a non-empty path are accepted; every other URL fails closed.**

1. Trim `url`. Reject empty strings, control characters, or lengths above `2048`.
2. Parse as an absolute URL:
   - Scheme must be exact `"https"` (never `"http"`, `"javascript"`, or `"file"`).
   - Host must be exact lowercase `"checkout.stripe.com"` (never subdomains like `"evil.checkout.stripe.com"` or suffix spoofs like `"checkout.stripe.com.evil.com"`).
   - Embedded username and password must both be absent.
   - Port must be absent or `443`.
   - Path must start with `"/"` and be longer than `1` character (e.g. `"/c/pay/cs_..."`).
3. On pass, return `{ valid: true, url: trimmed }`. On failure, return `{ valid: false, error: "Refused untrusted checkout URL: expected https://checkout.stripe.com/." }`.

For example: `"https://checkout.stripe.com/c/pay/cs_live_abc"` returns `{ valid: true, url: "https://checkout.stripe.com/c/pay/cs_live_abc" }`, while `"https://checkout.stripe.com.evil.com/pay"` and `"http://checkout.stripe.com/c/pay/cs_1"` both return `{ valid: false, error: "Refused untrusted checkout URL: expected https://checkout.stripe.com/." }`.

## Running billing CLI subcommands

### `run_billing_command`

Executes one `pdd billing` subcommand against PDD Cloud using the authenticated GitHub bearer token and returns `{ exit_code, stdout, stderr }` with every non-empty stream ending in `\n` and all secrets redacted.

**Every mutating command validates inputs and human confirmation before making any network call, and zero bearer tokens, raw payment method IDs (`pm_...`), or internal `api_usd` fields ever appear in `stdout` or `stderr`.**

Shared endpoint, auth, and redaction rules:

- Base URL resolves from `PDD_ACCOUNTS_URL`, else `PDD_CLOUD_URL`, else `https://accounts.promptdriven.ai`, rejecting non-HTTPS non-loopback origins before calling `cloud.request`.
- Missing or blank `token` fails closed with exit `1`, `"Sign in with gh auth login or set PDD_TOKEN before using pdd billing.\n"` on `stderr`, and `0` `cloud.request` calls.
- Redact the active `token`, any `gh[pousr]_...` / `Bearer ...` secret, and any raw Stripe payment method ID (`pm_...`) from all human and JSON outputs and error messages (scrubbing `api_usd` and `stripe_payment_method_id` fields from responses).
- Exact `cloud.request` call shape: `GET` and body-less `POST`/`DELETE` pass `{ method, url, token }`; `POST /v2/billing/checkout` passes `{ method: "POST", url, token, headers: { "Idempotency-Key": key }, body }`; `PUT` passes `{ method: "PUT", url, token, body }`.
- Saved non-sensitive location lives at `<home>/.pdd/billing-location.json` (`0600`). Reading ignores missing files and symlinks; writing refuses symlinks (`kind: "symlink"`) fail-closed before writing.

Subcommands:

- **`status` (also default for bare `pdd billing [--json]`):**
  - Calls `GET /v2/billing/wallet`.
  - Plain text prints balance (`balance_credits` or `balance_pddc`), 3-bucket breakdown (`Gift`, `Earned`, `Purchased`, plus `Pending earn` and `Gift expires` when present), `Unpaid debt` when `balance_pddc < 0`, `Spend rate` (`buy_credits_per_usd` / `spend_multiplier`), `Starter credits` claimed/eligible state, `Auto-reload` summary (`on`/`off`, threshold, amount, masked card `brand •••• last4` only, `reconfirm required` if `needs_reconfirm`), and `Shared seats` count/list when non-empty.
  - `--json` emits `{ ok: true, command: "status", wallet, pricing_model, buy_credits_per_usd, spend_multiplier, starter_grant_pddc, auto_reload, shared_seats, custom_topup }` (scrubbing any `api_usd` or raw `stripe_payment_method_id` keys).
- **`packs` (`pdd billing packs [--json]`):**
  - Calls `GET /v2/billing/wallet`.
  - Plain text lists each published pack (`pack_id`, `$USD`, `total_pddc` credits) plus custom top-up bounds (`min_usd_cents..max_usd_cents`, `step_usd_cents`, `remaining_usd_cents`, `beta_wallet_cap_usd_cents`).
  - `--json` emits `{ ok: true, command: "packs", buy_credits_per_usd, packs, custom_topup }`.
- **`history` (`pdd billing history [--limit N] [--raw] [--json]`):**
  - Validates `--limit` in `1..200` (default `50`; out-of-range exits `2` with `0` HTTP calls).
  - Calls `GET /v2/billing/wallet?limit=<N>`.
  - By default prints grouped `recent_activity` (falling back to `recent_ledger` if `recent_activity` is empty); `--raw` prints `recent_ledger`.
  - `--json` emits `{ ok: true, command: "history", raw, limit, items }`.
- **`claim-starter` (`pdd billing claim-starter [--json]`):**
  - Calls `POST /v2/billing/wallet/starter-grant`.
  - Prints whether credits were newly granted (`credited_pddc`) or `already_granted` and the updated `balance_pddc`.
  - `--json` emits `{ ok: true, command: "claim-starter", credited_pddc, already_granted, balance_pddc }`.
- **`buy` (`pdd billing buy <PACK | --usd N | --credits N> [--country CC --state ST --zip ZIP] [--city CITY] [--use personal|business] [--save-location] [--idempotency-key KEY] [--no-open] [--wait] [--json]`):**
  1. Require exactly one purchase target: positional `PACK`, `--usd N` (whole dollars `5..100` converted to `custom_usd_cents = N * 100`), or `--credits N` (positive integer `custom_pddc`). Zero or multiple targets exit `2` with `0` HTTP calls.
  2. Resolve CA SB 122 sourcing: use CLI flags (`--country`, `--state`, `--zip` or alias `--postal-code`, `--city`, `--use`) if any location flag is given; otherwise load `<home>/.pdd/billing-location.json` via `fs.read` (ignoring symlinks/missing). Validate with `validate_billing_sourcing`. If invalid or absent, fail closed with exit `2` (and structured JSON `{ ok: false, error: "sourcing_address_required", missing_fields, detail }` when `--json`), making `0` `cloud.request` calls!
  3. When `--save-location` is set (and sourcing came from valid flags), save `{ country, state?, postal_code?, city?, use }` to `<home>/.pdd/billing-location.json` via `fs.write` (mode `0600`, refusing symlinks).
  4. Resolve `Idempotency-Key`: use caller's `--idempotency-key` if provided, else call `ids.uuid`.
  5. Call `POST /v2/billing/checkout` with header `Idempotency-Key: <key>` and body `{ pack_id | custom_usd_cents | custom_pddc, sourcing, use, requested_tax_mode: "exclusive" }`.
  6. Validate response `checkout_url` via `validate_stripe_checkout_url`. If invalid, exit `1` with `"Refused untrusted checkout URL: expected https://checkout.stripe.com/.\n"` on `stderr` and make `0` `browser.open` calls!
  7. Print pre-tax amount, `tax_quote` breakdown (jurisdiction, tax cents, gross total, and any `statutory_notice`) when present, and the validated `checkout_url`. Call `browser.open` with `checkout_url` only when `--no-open` is not set (and not `--json` with `--no-open`).
  8. `--json` emits `{ ok: true, command: "buy", session_id, checkout_url, pack_id, usd_cents, base_pddc, bonus_pddc, total_pddc, tax_quote, idempotency_key, opened_browser }`.
  9. When `--wait` is set, poll `GET /v2/billing/wallet` until `paid_credits` or `balance_pddc` increases above the pre-checkout snapshot (or bounded poll timeout).
- **`receipt` (`pdd billing receipt <PAYMENT_REF> [--json]`):**
  - Requires non-empty `PAYMENT_REF` (missing exits `2`, `0` HTTP calls).
  - Calls `GET /v2/billing/receipts/<percent_encoded_payment_ref>`.
  - Plain text prints receipt ID, transaction ref, issued time, item description, sale price, discount, tax collected, gross total, jurisdiction/district/rate, and statutory notice when present.
  - `--json` emits `{ ok: true, command: "receipt", receipt }`.
- **`auto-reload` (`pdd billing auto-reload [status | setup | set | remove-card]`):**
  - `status` (default): calls `GET /v2/billing/wallet` and displays the `auto_reload` section (masked card `brand` + `last4` only).
  - `setup [--threshold N] [--amount N] [--country CC --state ST --zip ZIP] [--no-open] [--json]`: fetches `GET /v2/billing/wallet` to obtain current `consent_epoch`, `buy_credits_per_usd`, and defaults, validates reload amount (`$10..$100` whole dollars -> `amount_pddc` and `authorized_usd_cents`) and positive `threshold_pddc` within `$100` credit cap, optionally attaches validated `sourcing`, calls `POST /v2/billing/auto-reload/setup`, validates `checkout_url` via `validate_stripe_checkout_url` (refusing untrusted URLs with `0` `browser.open` calls), and prints/opens the $0 Stripe Setup Checkout URL.
  - `set --on|--off [--threshold N] [--amount N] [--max-gross USD] [--country CC --state ST --zip ZIP] [--confirm-tax-consent] [--yes] [--json]`: **CLI-only.**
    - Require exactly one of `--on` or `--off` (else exit `2`, `0` HTTP calls).
    - When `--off`: fetches current wallet defaults if `--threshold`/`--amount` omitted and sends `PUT /v2/billing/auto-reload` with `enabled: false`.
    - When `--on`: fetches `GET /v2/billing/wallet` for `consent_epoch`, `buy_credits_per_usd`, and current settings; computes `authorized_usd_cents` and `authorized_max_gross_usd_cents` (defaulting to `authorized_usd_cents` plus a 15% tax buffer or caller's `--max-gross`, requiring `authorized_max_gross_usd_cents >= authorized_usd_cents`); requires either explicit `--confirm-tax-consent` + `--yes` OR interactive TTY confirmation (`confirmation_reply` of `"y"` or `"yes"`) after displaying the exact max gross dollar cap and CA SB 122 tax/use-tax disclosure. If unconfirmed, exits `2` with `0` `PUT /v2/billing/auto-reload` calls! When confirmed, sends `PUT /v2/billing/auto-reload` with `enabled: true`, `threshold_pddc`, `amount_pddc`, `authorized_usd_cents`, `consent_epoch`, `authorized_max_gross_usd_cents`, `tax_consent_accepted: true`, `use_tax_disclosure_accepted: true`, and optional validated `sourcing`.
  - `remove-card [--yes] [--json]`: **CLI-only.** Requires `--yes` or interactive TTY confirmation (`"y"`/`"yes"`). Without confirmation, exits `2` with `0` HTTP calls. When confirmed, calls `DELETE /v2/billing/auto-reload/card`.
- **`reserve` (`pdd billing reserve <LABEL|SEAT_ID> <PERCENT> [--json]`):** **CLI-only.**
  - Requires `<LABEL|SEAT_ID>` and whole integer `<PERCENT>` in `1..99` (rejects `0`, `100`, negative, or non-integer with exit `2`, `"Choose a whole reserve percentage from 1 to 99.\n"` on `stderr`, and `0` HTTP calls).
  - Calls `PUT /v2/billing/seats/<percent_encoded_seat_id>/reserve` with `{ "reserve_percent": PERCENT }`.
  - When `PERCENT < 30`, includes warning `"Warning: A reserve below 30% may leave little room for your own jobs."` in plain text (and `warning` string in `--json`).
  - `--json` emits `{ ok: true, command: "reserve", seat_id, reserve_percent, warning? }`.

For example: calling `run_billing_command` with `{ action: "buy", args: ["starter"], options: { "--no-open": true }, env: {}, home: "maya", token: "gho_tok" }` when no saved `~/.pdd/billing-location.json` exists fails closed with `exit_code: 2`, `0` `cloud.request` calls, and tells the caller which sourcing fields (`country`, plus `state` and `postal_code` for US) are required.
