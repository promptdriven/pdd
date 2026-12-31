# Manage PDD Cloud billing credits and safe checkout from the CLI

As a developer using PDD Cloud, I want `pdd billing` commands to check my wallet, packs, history, and tax receipts, claim starter credits, buy credits through a validated Stripe Checkout link with CA SB 122 tax sourcing, and confirm auto-reload or seat reserves in my terminal, so that billing works completely from the CLI without silent charges or secret leaks.

## Acceptance criteria

1. **wallet-packs-and-history** `pdd billing status --json` and `pdd billing packs --json` read `GET /v2/billing/wallet` and return balances, packs, and masked card `brand`/`last4` without exposing `api_usd` or raw `pm_` IDs; `pdd billing history --limit 10 --json` calls `GET /v2/billing/wallet?limit=10`.
2. **starter-grant-and-receipt** `pdd billing claim-starter --json` posts to `POST /v2/billing/wallet/starter-grant` and returns `credited_pddc` and `balance_pddc`; `pdd billing receipt pi_test_123 --json` reads `GET /v2/billing/receipts/pi_test_123` and returns itemized sale price, tax, and gross total.
3. **buy-sourcing-and-stripe-guard** `pdd billing buy starter --country US --state CA --zip 94105 --no-open --json` sends `sourcing.first_use_address` plus a UUID `Idempotency-Key` to `POST /v2/billing/checkout`, validates `https://checkout.stripe.com/`, and returns the tax quote and checkout URL; omitting sourcing with no saved location fails closed with exit 2 and zero HTTP calls; an untrusted non-Stripe `checkout_url` fails closed with exit 1 and zero browser opens.
4. **auto-reload-confirmation-guard** `pdd billing auto-reload set --on --threshold 2000 --amount 10000` without interactive confirmation or `--confirm-tax-consent --yes` fails closed with exit 2 and zero `PUT /v2/billing/auto-reload` calls, while passing `--confirm-tax-consent --yes` sends `PUT /v2/billing/auto-reload` with `authorized_max_gross_usd_cents` and tax consent; `pdd billing auto-reload remove-card` requires confirmation before calling `DELETE /v2/billing/auto-reload/card`.
5. **seat-reserve-bounds-and-warning** `pdd billing reserve seat-1 20 --json` calls `PUT /v2/billing/seats/seat-1/reserve` with `reserve_percent: 20` and warns that a reserve below 30% may leave little room for your own jobs, while `pdd billing reserve seat-1 0` and `100` exit 2 with zero HTTP calls.
6. **secret-redaction-on-errors** When PDD Cloud returns an error echoing the active bearer token or a raw `pm_raw_test_99` payment method ID, `pdd billing` redacts both before writing `stdout` or `stderr`.

## Rules to check

- Checkout and auto-reload setup never display or open any URL outside `https://checkout.stripe.com/`. Forbidden: calling `browser.open` or returning `exit_code: 0` when `checkout_url` has a non-Stripe host or `http://` scheme.
- Non-TTY `pdd billing buy` without CA SB 122 sourcing and unconfirmed `auto-reload set`/`remove-card` or out-of-range `reserve` never send mutating HTTP requests. Forbidden: calling `cloud.request` on invalid/unconfirmed mutations.
