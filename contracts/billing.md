# Billing v2 CLI and MCP tool contracts

Owner: cli

## Entity map

```mermaid
erDiagram
    BillingLocation {
        string country "ISO-2 uppercase country code"
        string state "2-letter US state when country is US"
        string postal_code "5-digit or ZIP+4 when country is US"
        string use "personal or business"
    }
    BillingTaxQuote {
        string quote_id PK "immutable quote identifier"
        int base_usd_cents "pre-tax price in USD cents"
        int tax_cents "separate tax in USD cents"
        int expected_gross_cents "gross total in USD cents"
        string jurisdiction "US-CA or ISO-2 jurisdiction"
    }
    BillingCheckoutResult {
        string session_id PK "Stripe Checkout Session id"
        string checkout_url "https://checkout.stripe.com/... URL"
        string pack_id "pack id or custom"
        int usd_cents "pre-tax USD cents"
        int total_pddc "total credits purchased"
    }
    BillingWalletSummary {
        int balance_pddc "total spendable credits"
        int gift_credits "promotional credits"
        int earned_credits "settled share-to-earn credits"
        int paid_credits "purchased credits"
        bool auto_reload_enabled "true when saved card reload is active"
    }
    BillingReceipt {
        string receipt_id PK "rcpt_<payment_ref>"
        string transaction_ref "payment reference"
        int sale_price_cents "pre-tax sale price in USD cents"
        int tax_collected_cents "tax collected in USD cents"
        int gross_total_cents "gross charged in USD cents"
    }
    McpToolCallResult {
        bool is_error "true on tool failure"
        string content_text "serialized JSON or error message"
    }

    BillingLocation ||..o{ BillingCheckoutResult : "sources tax"
    BillingTaxQuote ||..|| BillingCheckoutResult : "quotes checkout"
    BillingWalletSummary ||..o{ BillingReceipt : "settles payment"
```

## Records

### BillingLocation
Writer: prompts/cli/billing.prompt.md. Non-sensitive tax sourcing address sent under `sourcing.first_use_address` for CA SB 122 compliance and optionally cached in `~/.pdd/billing-location.json` (`0600`).

| Field | Type | Req | Rules |
|---|---|---|---|
| country | text | yes | 2-letter uppercase ISO-3166-1 alpha-2 country code (`^[A-Z]{2}$`). |
| state | text | no | Required when `country` is `"US"`: valid 2-letter US state or `"DC"` code. |
| postal_code | text | no | Required when `country` is `"US"`: 5-digit ZIP or ZIP+4 (`^\d{5}(?:-\d{4})?$`); optional up to `32` chars for non-US. |
| city | text | no | Optional trimmed city name, up to `100` chars. |
| use | text | no | `"personal"` (default) or `"business"`. |

### BillingTaxQuote
Writer: prompts/cli/billing.prompt.md. Pre-checkout CA SB 122 tax quote returned by `POST /v2/billing/checkout`.

| Field | Type | Req | Rules |
|---|---|---|---|
| quote_id | text | yes | Immutable quote identifier. |
| base_usd_cents | integer | yes | Pre-tax price in integer USD cents. |
| discount_cents | integer | yes | Discount in integer USD cents (`>= 0`). |
| discounted_base_cents | integer | yes | Pre-tax subtotal after discount in USD cents. |
| taxable_base_cents | integer | yes | Taxable base in USD cents. |
| tax_cents | integer | yes | Separately stated tax in USD cents (`>= 0`). |
| expected_gross_cents | integer | yes | Gross checkout total (`discounted_base_cents + tax_cents` for exclusive mode). |
| currency | text | yes | Lowercase currency code (`"usd"`). |
| units_pddc | integer | yes | Credits quoted. |
| tax_mode | text | yes | `"exclusive"`, `"inclusive_sales_reimbursement"`, or `"inclusive_use_tax"`. |
| tax_type | text | yes | Tax classification reported by PDD Cloud. |
| jurisdiction | text | yes | Jurisdiction code such as `"US-CA"` or `"GB"`. |
| district_code | text | yes | Local tax district code or empty string. |
| effective_rate_bps | integer | yes | Effective tax rate in basis points (`0..10000`). |
| tax_decision | text | yes | Decision label reported by PDD Cloud. |
| statutory_notice | text | no | Optional statutory tax disclosure notice. |

### BillingCheckoutResult
Writer: prompts/cli/billing.prompt.md. Human-gated Stripe Checkout browser handoff payload returned by `POST /v2/billing/checkout`.

| Field | Type | Req | Rules |
|---|---|---|---|
| session_id | text | yes | Stripe Checkout Session ID. |
| checkout_url | text | yes | Strictly validated `https://checkout.stripe.com/...` URL with no embedded credentials. |
| pack_id | text | yes | Published pack ID or `"custom"`. |
| usd_cents | integer | yes | Pre-tax purchase amount in integer USD cents. |
| base_pddc | integer | yes | Base credits in integer PDDC. |
| bonus_pddc | integer | yes | Bonus credits in integer PDDC (`0` for standard packs). |
| total_pddc | integer | yes | Total credits granted upon human payment settlement. |
| tax_quote | object | no | Optional [BillingTaxQuote](#billingtaxquote) returned by PDD Cloud. |

### BillingWalletSummary
Writer: prompts/cli/billing.prompt.md. Person-facing Billing v2 wallet view from `GET /v2/billing/wallet`. Never includes internal `api_usd`, raw pricing knobs, bearer tokens, or raw Stripe payment method IDs (`pm_...`).

| Field | Type | Req | Rules |
|---|---|---|---|
| wallet | object | yes | `{ github_id, balance_pddc, balance_credits?, gift_credits?, gift_expires_at?, earned_credits?, paid_credits?, pending_earn_credits?, starter_granted, auto_reload_enabled, approved, share_approval_pending?, company_covered? }`. |
| buy_credits_per_usd | integer | no | Credits purchased per `$1` USD (typically `1000`). |
| spend_multiplier | text | no | Active public spend multiplier string (e.g. `"1.00"`). |
| starter_grant_pddc | integer | yes | Starter grant credit amount. |
| packs | array | yes | Published credit packs `{ pack_id, usd_cents, base_pddc, bonus_bps, bonus_pddc, total_pddc }`. |
| custom_topup | object | no | `{ min_usd_cents, max_usd_cents, step_usd_cents, beta_wallet_cap_usd_cents, remaining_usd_cents, min_pddc, max_pddc, step_pddc }`. |
| auto_reload | object | no | `{ enabled, needs_reconfirm?, reconfirm_reason?, consent_epoch?, threshold_pddc, amount_pddc, authorized_usd_cents?, card: { brand, last4 } \| null, status, last_error?, last_at? }`. |
| shared_seats | array | no | Owned shared seats `{ seat_id, reserve_percent }`. |
| recent_ledger | array | yes | Raw ledger entries `{ entry_id, kind, delta_pddc, balance_after_pddc, created_at }`. |
| recent_activity | array | no | Grouped activity rows `{ activity_id, kind, calls, models, delta_pddc, balance_after_pddc, created_at, ... }`. |

### BillingReceipt
Writer: prompts/cli/billing.prompt.md. Owner-scoped private tax receipt returned by `GET /v2/billing/receipts/{payment_ref}`.

| Field | Type | Req | Rules |
|---|---|---|---|
| receipt_id | text | yes | Receipt identifier (`rcpt_<payment_ref>`). |
| transaction_ref | text | yes | Payment reference string. |
| issued_at | text | yes | UTC ISO-8601 issue timestamp. |
| item_description | text | yes | Human-readable credit purchase description. |
| units_pddc | integer | yes | Credits purchased. |
| currency | text | yes | Currency code (`"usd"`). |
| sale_price_cents | integer | yes | Pre-tax sale price in USD cents. |
| discount_cents | integer | yes | Discount in USD cents. |
| tax_collected_cents | integer | yes | Tax collected in USD cents. |
| gross_total_cents | integer | yes | Total paid in USD cents. |
| tax_type | text | no | Tax type label. |
| tax_mode | text | no | Tax mode label. |
| jurisdiction | text | no | Tax jurisdiction code. |
| district_code | text | no | Local tax district code. |
| rate_bps | integer | no | Effective tax rate in basis points. |
| statutory_notice | text | no | Optional statutory tax disclosure text. |

### McpToolDefinition
Writer: prompts/cli/mcp-multiplexer.prompt.md. One MCP tool entry returned by `tools/list`.

| Field | Type | Req | Rules |
|---|---|---|---|
| name | text | yes | Tool identifier (`try_*` from Prompt Interpreter or `pdd_*` native Rust tool). |
| description | text | yes | Concise plain-English summary including safety tier (read-only or browser-gated). |
| inputSchema | object | yes | JSON Schema object for tool `arguments`. |

### McpToolCallResult
Writer: prompts/cli/mcp-multiplexer.prompt.md. MCP `tools/call` response envelope returned over JSON-RPC 2.0 stdio.

| Field | Type | Req | Rules |
|---|---|---|---|
| content | array | yes | Non-empty array of `{ type: "text", text }` blocks with secrets redacted. |
| structuredContent | object | no | Optional redacted structured JSON payload on success. |
| isError | bool | no | `true` when the tool returned a domain or API error; omitted or `false` on success. |
