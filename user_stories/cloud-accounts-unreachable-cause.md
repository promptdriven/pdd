# Explain why Cloud Accounts is unreachable

As a developer running `pdd accounts list`, `pdd claude`, `pdd codex`, or `pdd agy`, I want pre-response Cloud Accounts failures to inspect the inner error chain and print the real cause plus one plain-English next step, so that a wrong certificate, DNS failure, or timeout is immediately actionable while PDD still fails closed.

## Acceptance criteria

1. **wrong-certificate-explains-cause** When a Cloud Accounts request hits a TLS certificate mismatch for `accounts.promptdriven.ai`, PDD exposes the inner certificate reason without the generic outer wrapper, prints "This computer reached the wrong server. Check /etc/hosts, your VPN, or your Wi-Fi sign-in page.", fails closed with `tls_error` in 1 HTTP call without retrying or bypassing TLS, and leaks zero secrets.
2. **dns-and-timeout-explain-cause** When DNS lookup fails, PDD returns `network_error` naming "DNS lookup failed" and "This computer cannot find the server. Check your internet connection.", retrying `GET` at most once; when a request times out, PDD returns `timeout` naming "The server did not answer in time. Try again.", never retrying `POST /v1/accounts/lease`.
3. **network-errors-redact-secrets** Connection-refused and generic network errors name the underlying failure kind and a plain-English next step while redacting URL credentials, bearer tokens, and known secrets.

## Rules to check

- PDD never bypasses or relaxes TLS verification on certificate mismatches. Forbidden: retrying `tls_error`, returning HTTP success on a wrong certificate, or hiding the inner cause behind only `error sending request for url`.
- Transport error messages never leak credentials or secrets. Forbidden: printing bearer tokens, URL passwords, or query secrets in error output.

```pdd-boundary
prompts/cli/login-pool.prompt.md
```
