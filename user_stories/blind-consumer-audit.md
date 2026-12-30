# Run a mechanically isolated blind-consumer audit

As a developer verifying consumer-facing deliverables before shipping, I want `pdd audit --blind` to isolate only public specs and contracts, probe live endpoints and CLIs black-box, enforce reproducer gates, and produce tamper-evident receipts for `pdd prove`, so that insider-suite blind spots are caught mechanically.

## Acceptance criteria

1. **mechanical-isolation-allowlist** Selecting the blind surface from a mixed repository admits only the 5 public consumer deliverables (`PRD.md`, `README.md`, `contracts/api.md`, `docs/prd.md`, `product/map.md`), sets `isolated_ok` to `true`, excludes all internal code, private tests, prompts, `user_stories/`, `.git/`, `.pdd/`, `.env`, code files inside `docs/`, symlinks, and `..` traversal paths, and returns the exact canonical manifest SHA-256 `f29975d45f79c793504976ccd4f02c863befa6fa7c07c6ee355c7dbcfa5ca048`.
2. **manifest-hash-determinism** Selecting the blind surface over the same repository entries supplied in reverse order produces the identical `manifest.sha256` (`f29975d45f79c793504976ccd4f02c863befa6fa7c07c6ee355c7dbcfa5ca048`) and sorted 5-file list.
3. **blackbox-canary-sla-and-parity** Scanning live black-box probe results detects a leaked confidential canary as a `critical` `canary-leak` finding while redacting the raw canary to `sha256:5cc7c64cfe99`, flags a `6200` ms response above the `5000` ms cold-start SLA as `high` `cold-start-sla`, flags `404` on `GET /sse` as `high` `surface-missing`, flags an unresolved `{{API_KEY}}` token as `high` `template-leak`, and flags a documented CLI command `companion pair` missing from `--help` as `high` `doc-cli-parity`.
4. **repro-gate-and-exit-codes** Evaluating the `--require-repro` gate admits a `critical` finding whose repro exits `1` (`verified-fails-head`), rejects a `high` finding with no repro (`rejected-no-repro`) and a `high` finding whose repro exits `0` (`rejected-did-not-fail`), keeps a `medium` finding (`not-required`), and returns `summary.outcome` `"Failed"` with `exit_code` `1`.
5. **prove-receipt-anti-tamper** Verifying a blind-audit receipt for `pdd prove` returns `valid: true` (`status: "Proved"`) only when non-dry-run, `HEAD` matches, and `blind_surface_manifest.sha256` matches, while rejecting `--dry-run` receipts (`status: "DryRun"`, `reason: "dry-run-cannot-prove"`) and tampered manifest digests (`status: "Stale"`, `reason: "manifest-sha-mismatch"`).

## What must not change

- Raw confidential canary values must never appear anywhere in finding titles, summaries, or evidence excerpts.
- Internal source code, private tests, prompts, `.git`, secrets, and symlinks must never be admitted into the blind-consumer manifest.

```pdd-boundary
prompts/cli/blind-audit.prompt.md
```
