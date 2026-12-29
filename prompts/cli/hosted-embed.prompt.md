---
kind: native-only
reason: Wraps live fetches, reads Story files, and obtains origin metadata through a Git subprocess.
---

# Hosted Interpreter browser handoff and job labels

Builds the browser handoff for a hosted session and attaches repository and Story labels to its jobs.

A developer can open a session inside the trusted website, see its context in Cloud, and tell when the website closed it. Story labels come from files included in the job upload.

**In short**
- Starts when the hosted runner opens a link, watches a session, or submits a job.
- The browser handoff needs a trusted web origin. Title reads stop at 4 KiB and the close lookup defaults to 3 seconds.
- Unavailable context leaves the direct URL or the original request and exit status available.

![Inputs, outputs and dependencies of cli/hosted-embed](../../.pdd/cards/cli/hosted-embed.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Port bindings

| Function | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `slugFromRemote`, `detectRepoSlug` | GitHub origin URL or working directory | Repository slug or empty text | — | Git |
| `allowedWebOrigin`, `storyLabel`, `buildHostedEmbedOpenUrl` | Origin, label or link with direct flag, environment and labels | Validated origin, label or browser URL | — | — |
| `billingOpenUrl` | URL, terminal flags, command options and environment | Validated billing URL or no URL | — | — |
| `watchTryClosedFromWebsite`, `finishTryExit` | Fetch and optional timeout, or exit code and closure verdict | Wrapped fetch and lookup, or code and message | — | HTTPS fetch |
| `openerCommand` | URL and platform | `{cmd, args}` | — | — |
| `storyPathForScenario`, `storyTitleForScenario` | Scenario or seed, and repository root for title lookup | Story path or title, or empty text | — | Filesystem |
| `tarPaths` | Archive bytes | Regular-file path set | — | — |
| `withJobContextHeaders` | Fetch with optional working directory and environment | Wrapped fetch | — | Git, filesystem, HTTPS fetch |

</details>

## Opening a session from the terminal

Maya runs `pdd .` in a checkout whose origin is `git@github.com:owner/demo.git`. The managed client gives her a session link ending in `/s/demo_42/`. With `PDD_WEB_ORIGIN=https://promptdriven.ai`, her browser opens `https://promptdriven.ai/account?tab=interpreter#s=demo_42&repo=owner%2Fdemo` when no Story label is available. She closes the session in the website. The terminal prints `This session was closed from the website.` and exits `0` after confirmation. **Direct opening stays available through `--direct` or `PDD_DIRECT_OPEN=1`.**

## Browser links and session end

**Only a trusted origin receives the session or run token.** Accept HTTPS on the default port for `promptdriven.ai` and its subdomains. Accept HTTP or HTTPS for loopback `localhost`, `127.0.0.1` and `[::1]`, including custom ports. Reject parsed credentials, query, fragment and non-root paths. Trim input and return the normalized origin. A true direct option or a trimmed, case-insensitive environment value of `1`, `true` or `yes` leaves the trimmed input URL intact.

The path must be `/s/<token>` or `/r/<token>`, optionally with a trailing slash. The token is `4` to `160` ASCII letters, digits, underscores or hyphens. Put it in the corresponding `s` or `r` fragment parameter. Add `repo` and `label` only when valid and nonempty. A label is the last nonempty path part after changing backslashes to slashes. Remove its final `.md` or `.json` without regard to ASCII case, retain ASCII letters, digits, underscore, period, space and hyphen, and cap it at `80` characters. The opener uses `open` on macOS, `cmd /c start` on Windows with an empty title and a quoted URL stripped of double quotes, and `xdg-open` elsewhere.

An explicit `{ direct: true }` from the runtime client accepts only `https://promptdriven.ai/account?tab=billing`. The billing link goes straight to the browser without adding session or repository data. Reject other schemes and destinations, embedded credentials, custom ports, extra parameters, and fragments. This path requires both stdout and stderr to be terminals. It is disabled by `--json`, `--no-open`, or a truthy `CI`, `CODEX_THREAD_ID`, `CLAUDECODE`, `ANTIGRAVITY_AGENT`, `GEMINI_CLI_SESSION*`, `PDD_NO_OPEN`, or `PDD_NONINTERACTIVE` value (treating empty, `0`, `false`, `no`, and `off` as off, ASCII case-insensitively).

After a fetch of `/v1/try/<id>/tests` returns `401`, `403` or `410`, the closure lookup can fetch the latest observed run’s `/v1/runs/<id>` on the same origin with `Accept: application/json` and the observed Authorization header if present. A `200` JSON reply with `ended_by: "website"` confirms the closure. A lookup timeout aborts the request and returns false. Without confirmation the exit helper returns the input numeric code or `0` for a non-number, with an empty message.

## Job context and upload membership

**Only `POST /v1/check`, `POST /v1/try`, and `POST /v1/try/<id>/call` gain job context headers.** Use the Git top-level directory or the resolved working directory when Git lookup fails. The top-level and origin lookups each have a `3000` ms timeout. When opted out (`repoMetadata.opt_out` is true, `PDD_NO_REPO_METADATA` is `1`, `true`, `yes`, or `on` in any case, or `PDD_TELEMETRY` is `0`, `false`, `off`, or `no` in any case), suppress both `X-PDD-Repo-Slug` and `X-PDD-Project-Id`, skip the Git fallback, and omit `repo` from the browser handoff link. Otherwise, when the Rust bridge supplies `repoMetadata`, attach its `repo_slug` as `X-PDD-Repo-Slug` and its opaque hashed `project_id` as `X-PDD-Project-Id` without re-querying Git; when `repoMetadata` is omitted, set `X-PDD-Repo-Slug` from Git’s origin when known. Recognize HTTPS, SSH and git+ssh URLs on `github.com`, plus the `git@github.com:` form. Use two slug parts of `1` to `100` ASCII letters, digits, underscores, periods or hyphens. Reject `.` and `..` as complete parts. Credentials, port, query and fragment do not contribute to the slug. Trim surrounding slashes and a case-sensitive `.git` ending from the path. `POST /v1/try/<id>/call` attaches only the repository metadata headers and skips story-title lookup.

Read the job’s JSON body or multipart `request`, with `scenario` taking precedence over `seed` unless null or missing. Normalize backslashes and remove one leading dot-slash prefix. Recognize `tests/<name>.json`, `tests/runtime/<name>.json` and their `.recorded.json` forms, a bare name without dots, or a Markdown path under `user_stories/` with optional subfolders. A bare name or scenario file maps to `user_stories/<name>.md`. Reject empty or absolute input and any occurrence of `..`.

Set `X-PDD-Story-Title` to the percent-encoded first level-one heading only when the matching Story belongs to the uploaded source and its resolved file stays inside the resolved repository. Strip an optional case-insensitive `Story:` prefix, collapse whitespace and retain at most `200` JavaScript string units. Read at most `4096` bytes.

Check the inline multipart `source` archive first. Otherwise match the job’s `source_sha256` to previously observed `POST /v1/trees` file keys or `POST /v1/sources` archive paths keyed by `x-source-sha256`. Tar membership accepts regular entries, ustar prefixes, pax `path` records and GNU long names. Strip a leading dot-slash prefix from recorded upload paths. Metadata wraps the original request and leaves the response available to the caller. A successful `2xx` check submission can write `1` with creation mode `0600` to an absolute `PDD_HOSTED_CHECK_MARKER` whose basename starts with `pdd-hosted-check-`.

| What goes wrong | What the person or caller sees | What the adapter does next |
|---|---|---|
| Missing trusted origin, direct opening, or an unrecognized URL path | Direct link | Returns the trimmed input URL. |
| Git lookup fails, Story context cannot be read, or the job lacks upload evidence | Available context only | Sends the request with any context it can establish. |
| Close lookup fails, times out, or returns a different verdict | Normal exit result | Returns no website-closure confirmation. |
| The check submit fails or the marker path is rejected or unwritable | Original submit result | Leaves marker creation best effort. |

## Runner checks

1. Run `node --test runtime-jit/hosted-context.test.mjs` and check trusted, direct, and rejected browser destinations and upload-gated titles.
2. Run a hosted session from a Git checkout and close it from the website. Expect the terminal to exit `0` with the closure message after a confirming reply.
