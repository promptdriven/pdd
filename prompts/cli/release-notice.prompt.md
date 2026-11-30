# Cached CLI release notice

Check GitHub Releases for newer `@promptdriven/pdd` versions using a private local cache with rate limiting and suppression controls. Keep version checks fast and quiet in CI, probes, and automated agent sessions while nudging interactive users toward `pdd upgrade`.

## Dependencies

None. Uses Layer-0 `src/shared/state-dir.mjs` (`resolvePddStateBase`) and `src/shared/atomic-fs.mjs` (`writeAtomicPrivate`).

## Domain decisions

### Version parsing and release selection

- `parseReleaseVersion(value)` extracts numeric `MAJOR.MINOR.PATCH` from `X.Y.Z`, `vX.Y.Z`, or `alpha-vX.Y.Z`, returning `null` when malformed.
- `isNewerRelease(candidate, current)` compares numeric `MAJOR`, `MINOR`, and `PATCH` components and returns `true` only when `candidate` is strictly greater than `current`.
- `pickLatestRelease(payload)` drops entries where `draft` is `true` and drops malformed tags.
- When any non-prerelease entry exists, exclude entries with `prerelease` set to `true` or tags containing a semver `-prerelease` suffix; fall back to non-draft prereleases only when the repository publishes exclusively prereleases.
- Sort remaining candidates by semver descending, breaking ties by `published_at` descending, so older backports never shadow newer versions.

### Cache, suppression, and refresh cadence

```mermaid
flowchart TD
  A["Check release notice"] --> B{"Suppressed by environment?"}
  B -->|Yes| Z["Return no notice"]
  B -->|No| C{"Cache fresh or in backoff?"}
  C -->|Yes| E{"Newer version and cadence met?"}
  C -->|No| D{"Interactive or fetch port supplied?"}
  D -->|No| E
  D -->|Yes| F["Fetch latest releases and update cache"]
  F --> E
  E -->|Yes| G["Return upgrade notice"]
  E -->|No| Z
```

- Suppression: return `null` immediately with zero writes or network calls when `PDD_NO_UPDATE_CHECK=1`, `PDD_PATH_PROBE=1`, `CI`, `PDD_AGENT_SESSION`, or `PDD_AUTOPILOT_CONTEXT` is set.
- Cache location: use `join(ports.stateHome, 'pdd', 'release-check.json')` when `ports.stateHome` is explicitly injected; otherwise use `join(resolvePddStateBase(env), 'release-check.json')` (`PDD_STATE_DIR`, else `XDG_STATE_HOME/pdd`, else `HOME/.local/state/pdd`).
- Write cache updates atomically with `writeAtomicPrivate` (file mode `0600`, directory mode `0700`).
- Refresh from `https://api.github.com/repos/promptdriven/pdd/releases?per_page=10` (1 s timeout) at most once per 24 h (`86400000` ms), only when `ports.fetchLatestRelease` is injected or `interactive` is `true` outside `NODE_TEST_CONTEXT`.
- Record a 1-hour error backoff in the cache after a failed fetch.
- Notice cadence: emit `A newer PDD release is available (CURRENT -> LATEST). To update, run: pdd upgrade` whenever a newer version is known on `isVersionCommand: true`, or at most once per 24 h on interactive commands.

## Operations

Module: `src/release-notice.mjs`

| Operation | Input | Output | Errors |
|---|---|---|---|
| `parseReleaseVersion` | `value` (string) | `{ major, minor, patch }` or `null` | None |
| `isNewerRelease` | `candidate` (string), `current` (string) | `boolean` | None |
| `pickLatestRelease` | `payload` (array of release records) | Latest release record or `null` | None |
| `checkReleaseNotice` | `{ currentVersion, isVersionCommand, interactive, env }`, `ports` (`stateHome?`, `fetchLatestRelease?`) | Notice string or `null` | None |
