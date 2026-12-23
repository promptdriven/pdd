# Run unattended in passkey-signed skip mode

As a maintainer running unattended proofs across worktrees, I want skip mode to run already-approved needs automatically while queuing anything new, unsigned, or unapproved instead of silently approving it, so that unattended runs never hang and never expand trust without my touch.

## Acceptance criteria

1. **passkey-enable-and-off** `pdd auto-approve on --owner promptdriven` requires a server-signed passkey verification, saves a path-independent owner policy outside the repo, and exits 0; `pdd auto-approve off` disables it with zero passkey prompts and exits 0.
2. **reject-forged-or-unsafe** `pdd auto-approve on --owner promptdriven` rejects an unsigned local approval with exit 3 and zero policy writes, ignores `pdd.json` or env overrides, and rejects `--unsafe-no-sandbox` with exit 2.
3. **skip-runs-approved** `pdd prove --dangerously-skip-permissions --json` runs approved `spawn`, `tool`, connected `test-api` below per-run and 24-hour caps, and previously approved unexpired `real` needs automatically with zero prompts and exits 0 (blocking a `real` need whose 24-hour grant cap is reached even if `pdd.json` omits `max_calls_per_24h`).
4. **skip-queues-unapproved** In skip mode, an unsigned skip policy, an omitted or unapproved repo owner, a new `test-api` host, an unpinned image, a higher cap, or an unapproved `real` need never runs silently: PDD skips cleanly, queues the item in `pdd approvals`, marks clauses "Not proved", and exits 3 with zero sandbox calls.
5. **skip-forbids-unsandboxed** `pdd prove --dangerously-skip-permissions --unsafe-no-sandbox --json` exits 2 before starting any sandbox or check.
6. **approvals-one-touch** `pdd approvals --json` lists queued items read-only, and `pdd approvals --approve --json` approves the entire queued list with one server-signed passkey touch, leaving the queue untouched with exit 3 if passkey verification fails.
