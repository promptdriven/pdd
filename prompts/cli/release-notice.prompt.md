# Cached CLI release notice

Parses release version tags, selects the newest stable GitHub release, caches checks outside user repositories for 24 hours, and prints one non-blocking update line on `stderr` with the matching update command.

People miss fixes if the CLI never mentions newer releases, yet hitting GitHub on every command slows down terminals and breaks scripted pipelines. Caching checks outside repositories with strict silence guards and short timeouts keeps commands fast and quiet.

**In short**
- Starts when `pdd --version` or an interactive CLI command checks whether a newer PDD release exists.
- Limits: GitHub API checks use a `1`-second timeout for `10` releases at most once every `24` hours (`1`-hour backoff on failure), saving cache in a `0700` dir and `0600` file.
- When it fails: any network, parse, or cache I/O error returns no notice silently and never changes the command's exit code.

![Inputs, outputs and dependencies of cli/release-notice](../../.pdd/cards/cli/release-notice.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `parse_release_version` | `{ value: text }` | `{ major: int, minor: int, patch: int }?` | — | — |
| `pick_latest_release` | `{ releases }` | `{ version: text, tag: text }?` | — | — |
| `check_release_notice` | `{ current_version: text, is_version_command: bool, interactive: bool, env, package_root? }` | `{ line?: text }` | — | `install-kind.classify_install_kind`, `fs.read`, `fs.write`, `http.get` |

## External ports

- `fs.read`
- `fs.write`
- `http.get`

## Dependencies

- [Global installation kind and Volta detection](install-kind.prompt.md)
- [InstallState](../../contracts/setup.md#installstate)

</details>

## Checking for an update with Omar

Omar runs `pdd --version` while installed on `0.1.28`. His cached `release-check.json` under `~/.local/state/pdd/` is older than 24 hours, so the module fetches the 10 most recent GitHub releases with a 1-second timeout. It ignores a draft release and a `0.2.1-beta.1` prerelease, picks stable `v0.2.0` as the newest release, and atomically saves `release-check.json` with mode `0600`. Because Omar installed via npm rather than PyPI, it returns `A newer PDD release is available (0.1.28 -> 0.2.0). To update, run: pdd update` for `stderr` while leaving `stdout` (`0.1.28\n`) and exit code `0` unchanged.

## Parsing tags, picking releases, and caching

### `parse_release_version`

**Extracts `major`, `minor`, and `patch` integers from `X.Y.Z`, `vX.Y.Z`, or `alpha-vX.Y.Z`, returning `null` for any malformed tag.**

For example: `alpha-v0.2.5` returns `{ major: 0, minor: 2, patch: 5 }`, while `release-latest` returns `null`.

### `pick_latest_release`

**Selects the newest non-draft release by descending SemVer (tie-breaking by `published_at` descending), preferring stable releases over prereleases whenever any stable release exists.**

Draft releases are always excluded. If at least one non-prerelease exists, every prerelease (`prerelease: true` or a tag containing `-<pre>`) is ignored; non-draft prereleases are considered only when zero stable releases exist. Sorting by descending SemVer ensures an older maintenance backport published later never shadows a newer release.

For example: given `v0.1.9` (published today), `v0.2.0` (published yesterday), and `v0.3.0-rc.1` (prerelease), it picks `v0.2.0`.

### `check_release_notice`

**Returns an optional single-line update notice using a 24-hour out-of-repo cache and 1-hour failure backoff without ever failing or slowing down normal CLI commands.**

- Silence guards: return `null` immediately with zero disk or network I/O whenever `PDD_NO_UPDATE_CHECK=1`, `PDD_PATH_PROBE=1`, `CI`, `PDD_AGENT_SESSION`, or `PDD_AUTOPILOT_CONTEXT` is set.
- Private cache location: save `<state_root>/release-check.json` atomically inside a `0700` directory with file mode `0600`, resolving `<state_root>` in priority order `PDD_STATE_DIR`, then `XDG_STATE_HOME/pdd`, then `~/.local/state/pdd`.
- Refresh and backoff: fetch `https://api.github.com/repos/promptdriven/pdd/releases?per_page=10` (`1`-second timeout) at most once every `24` hours when `interactive` is `true` (or when an HTTP port is injected), saving a `1`-hour error backoff on failure. Any network, parse, or cache I/O failure returns `null` silently.
- Notice cadence and channel command: format `A newer PDD release is available (<CURRENT> -> <LATEST>). To update, run: <COMMAND>`. Emit it on `--version` whenever a newer version is known, or at most once per `24` hours on interactive commands. Use the PyPI upgrade command (such as `uv tool upgrade pdd-cli`) when `install-kind.classify_install_kind` reports `pypi`, and `pdd update` otherwise.

For example: when `CI=1` is set in the environment, `check_release_notice` returns `null` immediately without reading `release-check.json` or calling `http.get`.
