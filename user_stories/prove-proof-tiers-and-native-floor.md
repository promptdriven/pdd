# Show proof tiers by default and enforce real-host floors on native-only boundaries

As a developer verifying a branch with `pdd prove`, I want proof tiers visible by default in human and JSON output and a fail-closed `real-host` floor whenever `kind: native-only` boundary files change, so that simulated tests never rubber-stamp native OS, hardware, or external-boundary edits.

## Acceptance criteria

1. **tiers-always-visible** Running `pdd prove` without `--verbose` prints `Proof tiers:` (`simulated`, `real-host run`, `adversarial run`) in human summary output and reports matching `proofTiers` statuses in `--json`.
2. **native-only-missing-real-host** Modifying a code file owned by a `kind: native-only` prompt when only `verify.test` or a `simulated` check runs returns `Not proved` with exit code 3 and `[native-only-real-host-required]` naming the boundary file and owning prompt.
3. **native-only-proved-real-host** Modifying a code file owned by a `kind: native-only` prompt covered by a passing `real-host` check returns `Proved` with exit code 0 and `proofTiers.realHost.status` set to `"Proved"`.
4. **native-only-base-trust-guard** Under default merge-base trust, stripping `kind: native-only` or a `Prompt:` header on the branch still enforces the merge-base `real-host` floor and returns `Not proved` with exit code 3 and `[native-only-real-host-required]`.
5. **required-tiers-floor** Configuring `verify.required_tiers` (such as `["real-host", "adversarial"]`) returns `Not proved` with exit code 3 and `[required-tier-not-proved]` when any listed tier is not `Proved`, and exits 0 once every listed tier is `Proved`.
6. **prompt-only-and-failure-precedence** Editing only a `kind: native-only` prompt with zero code files changed still reports `Lint clean · no code files changed` with exit code 0, and a failing `real-host` check on a `native-only` boundary exits 1 (`Failed`) rather than 3 (`Not proved`).

```pdd-boundary
prompts/cli/prove.prompt.md
```
