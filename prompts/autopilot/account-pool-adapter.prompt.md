# Autopilot account pool adapter

Own `src/autopilot/account-pool-adapter.mjs`. It adapts Autopilot
provider runs onto PDD's existing Cloud Accounts and local login pool
subsystems while enforcing an unconditional hard block on credit-spending and
reset-spending accounts, live-clock cooldown expiration, isolated overlay
cleanup, and outbound secret redaction.

## Domain decisions

- **Declarative pool routing (`acquireProviderAccount`).** Reads own-property
  `providerConfig.account_pool`. Empty strings, `'none'`, `'off'`, or values
  outside the supported pool kinds (`codex`, `claude`, `gemini`, `agy`) bypass
  pooling and return `status: 'none'` with a shallow copy of `env`,
  `lease: null`, `skippedCreditCount: 0`, and `extraArgs: []`.
- **Clock normalization and live-clock cooldown recovery.** Accepts `now` as
  either a finite epoch-millisecond number or a clock function (defaulting to
  `Date.now`), passing numeric `nowMs` to cooldown readers/writers and
  `() => nowMs` to selectors/leasers. Cooldowns are active strictly while
  `until > nowMs`, so accounts recover automatically once `nowMs >= until`.
- **Unconditional credit and reset hard block.** Every candidate account in
  both Cloud and local pools is checked with `isCreditOrResetAccount`
  (`credits === true || allowReset === true || allow_reset === true`). Matching
  accounts are never leased or probed, are counted accurately in
  `skippedCreditCount` even when a subsequent non-credit account succeeds, and
  have any skipped Cloud lease released immediately via `releaseCloudLease`.
  When all matching candidates are credit-guarded or reset-guarded, acquisition
  fails closed with `status: 'all_cooling'`, `env: null`, and `lease: null`.
- **PDD Cloud pool path (`codex`, `claude`).** Activates when no explicit local
  `pool` or `poolPath` is supplied and `isCloudAccountsActive` returns `true`
  for the kind. The agy provider uses the local pool even when a Cloud agy seat is enrolled because Autopilot has no agy Cloud step overlay. Runs a bounded `leaseCloudAccount` loop (`<= 12` rounds with
  `updateState: false` so screened credit/reset accounts never taint local
  active metadata, or uses an injected `selectCloudPoolLogin` port with
  `allowCredits: false`), skipping reauth-required, credit/reset, active inline
  cooling (`until > nowMs`), and malformed cooling (`hasInvalidCooling`)
  accounts on BOTH Cloud branches (releasing skipped leases immediately via
  `releaseCloudLease`) without looping on duplicate skipped IDs. Prepares
  isolated step overlays via `prepareCloudStepExecution`, releasing the Cloud
  lease if overlay setup throws, registers env secrets via `registerEnvSecrets`,
  and forwards `extraArgs` (such as Claude `--settings`).
- **Inline `accounts` descriptor path.** When `opts.accounts` is explicitly
  passed as an array (leaving Cloud and `pool.json` paths unchanged when
  omitted), evaluates matching unpaused descriptors (`kind` or `provider` equals
  `poolKind`) using prototype-safe own-property reads (`Object.hasOwn`). Hard-
  blocks `isCreditOrResetAccount` entries (`credits`, `allowReset`,
  `allow_reset`) while tracking exact `skippedCreditCount`, skips inline active
  or malformed cooling timestamps (`cooling.until`/`wake_at`, `coolingUntil`,
  `cooling_until`, `wake_at` strictly `> nowMs` or unparseable) as well as
  persisted disk cooldowns read via `readPoolCooldowns({ stateRoot, now })`,
  runs optional `ports.probeLogin` failing closed unless the probe returns
  `true` or own `{ ok: true }`, builds the child environment via
  `loginEnvironment` + `registerEnvSecrets`, and returns a `'local'` lease so
  `releaseProviderAccount(lease, { rateLimited: true, now })` persists cooldowns
  to `<stateRoot>/login-pool.json`.
- **Local `pool.json` path.** Resolves `poolPath` via `resolvePoolPath` when no
  preloaded `pool` is passed; returns `status: 'none'` if unconfigured or if no
  unpaused logins match the provider kind. Pre-counts and removes credit/reset
  entries before any login probe, filters malformed (`hasInvalidCooling`) and
  active inline (`cooling.until > nowMs`) cooling entries fail-closed,
  normalizes `FOLDER_KEY` (`codexHome`, `claudeConfigDir`, `geminiCliHome`,
  `appDataDir`) and `configHome` into `configDir` for inline pools, delegates
  cooldown and probe selection to `selectPoolLogin` with `allowCredits: false`
  and `allowLimited: false`, re-verifies the selected login against
  `isCreditOrResetAccount`, and registers env secrets in memory.
- **Idempotent non-throwing release (`releaseProviderAccount`).** Safe inside
  `finally` blocks; ignores `null` or already-released leases. On Cloud leases,
  isolates `reportCloudAccountUsage` + `extractRateLimitReport` (never calling
  `exhaustCloudPoolLogin`, which would leak a replacement lease) in its own
  `try/catch` so `releaseCloudLease` always runs in a separate `try/catch` even
  when usage reporting throws, and sets `released` to `false` if
  `releaseCloudLease` itself throws. On local leases, records cooldowns via
  `markLoginExhausted` when `rateLimited` is `true` or `outcome === 'rate_limited'`.
  Always invokes `lease.cleanup()` in `finally` to remove temporary overlays
  and signal hooks, redacting any caught error via `redactOutbound`.

| Case | Enforcement rule | Returned status / side effect |
|---|---|---|
| `account_pool` empty, `'none'`, `'off'`, or unconfigured | Bypass pooling | `status: 'none'`, `lease: null`, `skippedCreditCount: 0` |
| `credits` / `allowReset` / `allow_reset` account | Hard-blocked before use; Cloud lease released | Increments `skippedCreditCount`; `all_cooling` if no others |
| Active cooldown (`until > nowMs`) vs expired (`<= nowMs`) | Strict live-clock comparison | Cooling skipped (`all_cooling` if all); expired eligible |
| `releaseProviderAccount` on rate limit or error | Non-throwing + `finally` `lease.cleanup()` | Records cooldown/usage, releases Cloud lease, removes overlay |

## Public contract

- `acquireProviderAccount({ providerConfig, env?, stateRoot?, now?, cwd?, poolPath?, pool?, accounts?, holderId?, ports? }, extraPorts?) -> Promise<{ env: Record<string, string>|null, lease: { source: 'cloud'|'local', provider: string, accountId: string, leaseId: string|null, account: open object, extraArgs: string[], overlayDir: string|null, cleanup: Function, released: boolean }|null, skippedCreditCount: number, status: 'ok'|'none'|'all_cooling', extraArgs: string[], resetAt?: number|null }>`
- `releaseProviderAccount(lease, { outcome?, rateLimited?, reason?, resetAt?, now? }?, extraPorts?) -> Promise<{ released: boolean, cleanedOverlay: boolean, recordedCooldown: boolean, error?: string }>`

## Dependencies

- Node built-in: `node:fs`.
- [Login pool](../cli/login-pool.prompt.md)
- [Autopilot outbound secret redaction](./secret-redaction.prompt.md)
