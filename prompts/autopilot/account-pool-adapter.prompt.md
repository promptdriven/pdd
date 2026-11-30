# Autopilot account pool adapter

Adapts Autopilot provider runs onto PDD Cloud Accounts and local login pools while enforcing an unconditional hard block on credit-spending and reset-spending accounts. Manages live-clock cooldown recovery, isolated step overlays, non-throwing cleanup, and outbound secret redaction.

## Dependencies

- Node built-in: `node:fs`.
- [Login pool](../cli/login-pool.prompt.md) — supplies Cloud leasing, local pool selection, cooldown state, and step overlays.
- [Autopilot outbound secret redaction](./secret-redaction.prompt.md) — supplies `registerEnvSecrets` and `redactOutbound`.

## Domain decisions

The rules below reference options fields on `acquireProviderAccount` (`providerConfig`, `env`, `stateRoot`, `now`, `cwd`, `poolPath`, `pool`, `accounts`, `holderId`, `ports`) and `releaseProviderAccount` (`lease`, `outcome`, `rateLimited`, `reason`, `resetAt`, `now`).

```mermaid
flowchart TD
    Start["Inspect providerConfig.account_pool"] --> Supported{"Supported pool kind"}
    Supported -->|"No"| Bypass["Return none with copied env"]
    Supported -->|"Yes"| Route{"Inline accounts, Cloud active, or local pool"}
    Route -->|"Inline accounts"| Inline["Filter unpaused, non-credit, non-cooling, probe"]
    Route -->|"Cloud active"| Cloud["Bounded lease loop skipping credit and cooling"]
    Route -->|"Local pool.json"| Local["Pre-filter credit and cooling then selectPoolLogin"]
    Inline --> Found{"Usable login acquired"}
    Cloud --> Found
    Local --> Found
    Found -->|"Yes"| Ready["Register env secrets and return active lease"]
    Found -->|"No"| Cooling["Return all_cooling fail-closed"]
```

### Routing, clock normalization, and credit/reset hard block

- Read own-property `providerConfig.account_pool`. Empty text, `"none"`, `"off"`, or values outside the supported kinds (`codex`, `claude`, `gemini`, `agy`) bypass pooling and return `status: "none"`, shallow-copied `env`, `lease: null`, `skippedCreditCount: 0`, and `extraArgs: []`.
- Normalize `now` as either a finite epoch-millisecond integer or a clock function (default `Date.now`), passing numeric `nowMs` to cooldown readers/writers and a clock thunk returning `nowMs` to selectors/leasers.
- Cooldowns are active strictly while `until` is greater than `nowMs`; accounts recover automatically once `nowMs` reaches or passes `until`.
- **Unconditional credit/reset block (`isCreditOrResetAccount`):** Never lease or probe any Cloud, inline, or local candidate whose `credits`, `allowReset`, or `allow_reset` is `true`.
  - Count every blocked candidate in `skippedCreditCount` (even if a later account succeeds) and release any skipped Cloud lease immediately via `releaseCloudLease`.
- If all matching candidates are credit-guarded, reset-guarded, or cooling, fail closed with `status: "all_cooling"`, `env: null`, and `lease: null`.

### Acquisition paths (`acquireProviderAccount`)

| Path | Activation condition | Screening, overlay, and lease behavior |
|---|---|---|
| Inline `accounts` | `opts.accounts` explicitly supplied as an array | Evaluates matching unpaused entries (`kind` or `provider` equals `poolKind`) via own properties; hard-blocks credit/reset; skips active or unparseable cooling (`cooling.until`, `cooling.wake_at`, `coolingUntil`, `cooling_until`, `wake_at`) and persisted `readPoolCooldowns` entries; requires optional `ports.probeLogin` to return `true` or own `{ok: true}`; builds env via `loginEnvironment` + `registerEnvSecrets`; returns a `"local"` lease persisting cooldowns to `<stateRoot>/login-pool.json`. |
| PDD Cloud (`codex`, `claude`) | No explicit `pool`/`poolPath` and `isCloudAccountsActive` is `true` | Runs bounded `leaseCloudAccount` loop (at most `12` rounds with `updateState: false` so screened accounts never taint active metadata) or injected `selectCloudPoolLogin` (`allowCredits: false`). On both branches skips reauth-required, credit/reset, active cooling, and malformed cooling (`hasInvalidCooling`) without looping on duplicate IDs, releasing skipped leases immediately. Prepares overlays via `prepareCloudStepExecution` (releasing lease if setup throws), registers secrets via `registerEnvSecrets`, and forwards `extraArgs` (e.g. Claude `--settings`). |
| Local `pool.json` | Fallback when Cloud inactive or explicit `pool`/`poolPath` given | Resolves `poolPath` via `resolvePoolPath` if `pool` omitted (returns `"none"` if unconfigured or no matching unpaused logins). Pre-counts/removes credit/reset entries before probing, filters malformed (`hasInvalidCooling`) and active cooling fail-closed, normalizes `codexHome`, `claudeConfigDir`, `geminiCliHome`, `appDataDir`, and `configHome` to `configDir`, calls `selectPoolLogin` (`allowCredits: false`, `allowLimited: false`), re-verifies `isCreditOrResetAccount`, and registers env secrets. |

### Idempotent non-throwing release (`releaseProviderAccount`)

- Safe inside `finally` blocks: ignores `null` or already-released leases and never throws.
- **Cloud leases:** Isolates `reportCloudAccountUsage` + `extractRateLimitReport` in its own error boundary (never calling `exhaustCloudPoolLogin`, which would leak a replacement lease) so `releaseCloudLease` always runs in a separate error boundary; sets `released: false` only if `releaseCloudLease` throws.
- **Local leases:** Calls `markLoginExhausted` when `rateLimited` is `true` or `outcome` is `"rate_limited"`.
- Always invokes `lease.cleanup()` in `finally` to remove temporary overlays and signal hooks, redacting any caught error with `redactOutbound`.

## Operations

Export `acquireProviderAccount` and `releaseProviderAccount` from `src/autopilot/account-pool-adapter.mjs`.

| Operation | Input | Output | Calls |
|---|---|---|---|
| `acquireProviderAccount` | `{providerConfig, env?, stateRoot?, now?, cwd?, poolPath?, pool?, accounts?, holderId?, ports?}`, optional `extraPorts` | Promise of `{env, lease, skippedCreditCount, status, extraArgs, resetAt?}` (`status`: `"ok"`, `"none"`, or `"all_cooling"`) | `isCloudAccountsActive`, `leaseCloudAccount`, `releaseCloudLease`, `selectCloudPoolLogin`, `prepareCloudStepExecution`, `resolvePoolPath`, `selectPoolLogin`, `readPoolCooldowns`, `loginEnvironment`, `registerEnvSecrets` |
| `releaseProviderAccount` | `lease`, optional `{outcome?, rateLimited?, reason?, resetAt?, now?}`, optional `extraPorts` | Promise of `{released, cleanedOverlay, recordedCooldown, error?}` | `reportCloudAccountUsage`, `extractRateLimitReport`, `releaseCloudLease`, `markLoginExhausted`, `redactOutbound` |

### Lease record shape

| Field | Type | Description |
|---|---|---|
| `source` | `"cloud"` or `"local"` | Origin pool subsystem. |
| `provider` | text | Resolved pool kind. |
| `accountId` | text | Leased account identifier. |
| `leaseId` | text or `null` | Cloud lease identifier, or `null` for local pools. |
| `account` | record | Selected account descriptor. |
| `extraArgs` | list of text | Provider CLI flags (such as `--settings`) to splice into invocation. |
| `overlayDir` | text or `null` | Isolated temporary overlay directory path, if created. |
| `cleanup` | function | Removes temporary overlays and signal hooks. |
| `released` | boolean | Guard preventing duplicate release actions. |
