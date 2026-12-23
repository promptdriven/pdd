# Connect and cap test APIs safely

As a developer whose app talks to Stripe and GitHub test APIs, I want PDD to keep test keys outside the sandbox with Touch ID signed approvals and enforce unbypassable call limits, so that repo code cannot leak keys or trigger runaway spend.

## Acceptance criteria

1. **connect-test-key** `pdd connect stripe` prints the need setup instructions, validates `sk_test_12345` against PDD's built-in pattern (or owner `--must-match` for custom hosts), verifies Touch ID / server-signed passkey approval, links the secret and approved limits to one repo through the signed OS keychain helper without echoing the key, and exits 0 (failing closed with exit 3 if keychain storage fails).
2. **reject-live-or-repo-pattern** `pdd connect stripe` rejects a live key `sk_live_99999` with exit 1 and zero keychain writes; repo-supplied `must_match`, unknown fields like `mounts`, invalid host syntax, or `--copy-host-auth` exit 2 with zero keychain writes.
3. **scoped-tool-token** `pdd connect gh-test` verifies passkey approval and stores a narrow single-test-repo scoped token for `api.github.com` without copying host auth folders, links it to one repo, and exits 0.
4. **proxy-key-swap-and-mask** The outside-sandbox proxy reads only signed repo-linked user approval, strips sandbox `Authorization` and `X-API-Key` headers, injects the test key only for approved hosts in the linked repo, masks the secret as `[REDACTED]` in returned logs, and blocks unlinked repos or unapproved hosts even when listed in `pdd.json`.
5. **unbypassable-caps** Effective caps use the lowest of repo, approved, profile, and non-optional built-in PDD limits for both per-run and per-24-hours; missing PDD limits, repo limits exceeding approved limits, or hitting either the per-run cap or 24-hour cap blocks the call immediately with zero secret injection.
6. **doctor-and-unconnected-run** `pdd doctor --json` lists "Connect stripe. Run pdd connect stripe." until connected and signed, `pdd test my-app --live-local --json` marks the clause "Not proved" with exit 3 and zero sandbox calls while unconnected or unlinked, and exits 0 with "Proved" once connected, repo-linked, and server-signed within caps.
