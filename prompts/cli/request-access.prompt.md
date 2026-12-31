# Waitlist access requests

Handles `pdd request-access` in the terminal to check PDD Cloud waitlist status, submit a new or rejected access request, wait for manual review, or record a deliverable contact email for approval notifications.

When a developer's GitHub email is private or their `gh` token lacks the `user:email` scope, PDD Cloud cannot notify them when access is approved unless the CLI validates and forwards a deliverable contact email without ever hanging non-interactive scripts or CI runs.

**In short**
- Starts when a person or coding agent runs `pdd request-access [--accept-terms --use-case CASE] [--email EMAIL] [--json] | --status [--json] | --wait [--json]`.
- Limits: contact email length `<= 254` characters (local part `1..=64`, domain labels `1..=63`), strictly rejects `@users.noreply.github.com` and `@noreply.github.com`, allows at most `3` interactive email attempts, and waits up to `10` minutes under `--wait`.
- When it says no: conflicting flags, missing non-interactive consent, or an invalid or noreply `--email` prints one line to `stderr`, leaves `stdout` empty, exits `2`, and makes zero network or prompt calls.

![Inputs, outputs and dependencies of cli/request-access](../../.pdd/cards/cli/request-access.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `validate_contact_email` | `{ email: text }` | `{ valid: bool, normalized?: text, error?: text }` | — | — |
| `run_request_access` | `{ status_only?: bool, wait?: bool, accept_terms?: bool, use_case?: text, email?: text, json?: bool, interactive?: bool, ci?: bool, env?: object }` | `{ exit_code: int, stdout: text, stderr: text }` | — | `request-access.validate_contact_email`, `cloud.request`, `tty.ask` |

## External ports

- `cloud.request`: calls `/v1/accounts/request-access` with `{ method: "GET" | "POST", path: "/v1/accounts/request-access", body?: object }` (omit `body` on `GET`) and returns `{ status: int, body: object }`.
- `tty.ask`: prompts an interactive terminal with `{ prompt: text }` and returns `{ answer: text | null }` (`null` on EOF).

## Dependencies

- [CliConfig](../../contracts/cli.md#cliconfig)
- [CliOutput](../../contracts/cli.md#clioutput)

</details>

## Joining the waitlist with a deliverable contact email

Maya signs in with `gh auth login` on a GitHub account whose email is private and runs `pdd request-access --accept-terms --use-case personal --email Maya@Example.org`. The CLI validates `Maya@Example.org`, normalizes it to `maya@example.org`, checks `GET /v1/accounts/request-access`, and submits `POST /v1/accounts/request-access` with `accept_terms: true`, `terms_version`, `use_case: "personal"`, and `contact_email: "maya@example.org"`. The service returns a `pending` snapshot with `has_contact_email: true`, so the CLI prints `Status: pending review` and exits `0`. If Maya had run interactively without `--email` and the server returned `has_contact_email: false`, the CLI would prompt once for an optional contact email (or let her press Enter to skip), while `--json` and `CI` runs never prompt on stdin. **Every validation failure stops with exit `2` before reading credentials or contacting PDD Cloud, and non-interactive or `--json` runs never wait for terminal input.**

## Validating contact emails

### `validate_contact_email`

Checks whether a user-supplied contact email is a deliverable, non-noreply address suitable for approval notifications.

**GitHub noreply addresses, raw control characters, and malformed inputs are always rejected before any network request is made.**

Check these rules from top to bottom:

| # | Condition | Result |
|---|---|---|
| 1 | Raw `email` contains any control character (before trimming, including `\n`, `\r`, or `\0`) | `{ valid: false, error: "Please provide a valid email address." }` |
| 2 | Trimmed `email` is empty, longer than `254` characters, contains whitespace, contains `..`, lacks a single `@`, has a local part outside `1..=64` chars or starting/ending with `.` or containing characters outside `[a-zA-Z0-9_+.-]`, has fewer than `2` domain labels, has a non-TLD label outside `1..=63` chars or not starting/ending with `[a-zA-Z0-9]` or containing characters outside `[a-zA-Z0-9-]`, or has a TLD outside `2..=63` ASCII letters | `{ valid: false, error: "Please provide a valid email address." }` |
| 3 | Lowercased trimmed email ends with `@users.noreply.github.com` or `@noreply.github.com` | `{ valid: false, error: "Please provide a deliverable email address (not a GitHub noreply address)." }` |
| 4 | Otherwise | `{ valid: true, normalized: "<lowercased trimmed email>" }` |

For example: `validate_contact_email` with `{ email: " Alice@Example.ORG " }` returns `{ valid: true, normalized: "alice@example.org" }`, while `{ email: "42+alice@users.noreply.github.com" }` returns `{ valid: false, error: "Please provide a deliverable email address (not a GitHub noreply address)." }` and `{ email: ".alice@example.com" }` returns `{ valid: false, error: "Please provide a valid email address." }`.

## Running waitlist access requests

### `run_request_access`

Checks waitlist status, waits for manual review, submits a waitlist application with optional `contact_email`, or backfills a missing contact email on an existing `pending` application, returning `{ exit_code, stdout, stderr }` where non-empty outputs end with `\n`.

**Invalid flags or emails exit `2` with zero external calls, interactive follow-up prompts appear only on a human TTY when `has_contact_email` is `false`, and `--json` or CI runs never prompt.**

```mermaid
flowchart TD
  Start["Validate flags and optional email"] --> BadArgs{"Invalid flags or email?"}
  BadArgs -- Yes --> ExitTwo["Print error and exit two"]
  BadArgs -- No --> Fetch["Fetch current access snapshot"]
  Fetch --> WaitMode{"Wait mode requested?"}
  WaitMode -- Yes --> Poll["Poll until non-pending or timeout"]
  Poll --> Render["Render text or JSON output"]
  WaitMode -- No --> StatusMode{"Status read or approved?"}
  StatusMode -- Yes --> Render
  StatusMode -- No --> PendingCheck{"Application already pending?"}
  PendingCheck -- Yes --> Backfill{"Missing email and email or TTY?"}
  Backfill -- Yes --> PostEmail["Submit contact email update"]
  Backfill -- No --> Render
  PostEmail --> Render
  PendingCheck -- No --> Submit["Submit waitlist application"]
  Submit --> NeedFollowup{"Pending without email on TTY?"}
  NeedFollowup -- Yes --> PostEmail
  NeedFollowup -- No --> Render
```

Compute `read_only = (status_only == true) || (wait == true)`. Treat `ci_active` as `true` when `ci == true` or when `env.CI` is a non-empty string other than `"0"` or `"false"` (ASCII case-insensitive). Compute `can_prompt = (interactive == true) && (json != true) && !ci_active`.

Check arguments in order before calling `cloud.request` or `tty.ask`:

| # | Condition | Result |
|---|---|---|
| 1 | `(status_only && wait)` or `(read_only && (accept_terms == true \|\| use_case present \|\| email present))` | `{ exit_code: 2, stdout: "", stderr: "Use --status or --wait separately from submission flags.\n" }` |
| 2 | `email` is present and `validate_contact_email({ email }).valid` is `false` | `{ exit_code: 2, stdout: "", stderr: "<error>\n" }` |
| 3 | `use_case` is present and not one of `personal`, `business`, `research`, `enterprise` | `{ exit_code: 2, stdout: "", stderr: "Choose personal, business, research, or enterprise.\n" }` |
| 4 | `!read_only && !can_prompt && (accept_terms != true \|\| use_case is absent) && (email is absent \|\| accept_terms == true \|\| use_case is present)` | `{ exit_code: 2, stdout: "", stderr: "Noninteractive submission requires --accept-terms and --use-case.\n" }` |

After validation passes, call `cloud.request` with `{ method: "GET", path: "/v1/accounts/request-access" }`. If the HTTP status is not `200`, or the body lacks `status` in `not_requested`, `pending`, `approved`, `rejected` or a non-empty `current_terms_version`, return `exit_code: 1`, `stdout: ""`, and one service error line on `stderr`.

Handle each state as follows:

- **`wait == true`:** while `snapshot.status == "pending"`, poll `GET /v1/accounts/request-access` every `15` seconds up to `10` minutes (`600` seconds), never calling `POST` or `tty.ask`. On timeout while still `pending`, return `{ exit_code: 1, stdout: "", stderr: "Timed out while access was pending. Check with \`pdd request-access --status\`.\n" }`. On transport/HTTP error return `exit_code: 1` with service error on `stderr`. Once `snapshot.status` is not `"pending"`, render `snapshot` (JSON if `json == true`, else text) and return `exit_code: 0` if `snapshot.status == "approved"` or `1` otherwise.
- **`status_only == true` or `snapshot.status == "approved"`:** make zero `POST` calls and zero `tty.ask` calls, render `snapshot`, and exit `0`.
- **`snapshot.status == "pending"`:**
  - If `email` was supplied via `--email` and `snapshot.has_contact_email == false`: call `cloud.request` with `{ method: "POST", path: "/v1/accounts/request-access", body: { contact_email: normalized_email } }`. On transport/HTTP error return `exit_code: 1`, `stdout: ""`, and service error on `stderr`. Otherwise replace `snapshot` with the response body, mark `contact_email_saved = (snapshot.has_contact_email == true)`, render `snapshot`, and exit `0`.
  - If `email` was supplied via `--email` and `snapshot.has_contact_email == true`: make zero `POST` calls, render `snapshot` (in text mode adding `A contact email is already on file for this pending request.`), and exit `0`.
  - If `email` was supplied via `--email` and `snapshot.has_contact_email` is omitted: make zero `POST` calls, render `snapshot` (in text mode adding `This server did not report contact email support; update it at https://promptdriven.ai/access.`), and exit `0`.
  - If `email` was absent, `snapshot.has_contact_email == false`, and `can_prompt == true`: run the optional interactive contact-email prompt below; if a valid email is supplied, call `cloud.request` with `{ method: "POST", path: "/v1/accounts/request-access", body: { contact_email: normalized } }` (on error return `exit_code: 1` with service error on `stderr`), replace `snapshot`, mark `contact_email_saved = (snapshot.has_contact_email == true)`, render `snapshot`, and exit `0`. Otherwise render `snapshot` and exit `0`.
  - Otherwise: make zero `POST` calls and zero `tty.ask` calls, render `snapshot`, and exit `0`.
- **`snapshot.status` is `"not_requested"` or `"rejected"`:**
  - If `!can_prompt && (accept_terms != true || use_case is absent)`: make zero `POST` calls and zero `tty.ask` calls, and return `{ exit_code: 2, stdout: "", stderr: "Noninteractive submission requires --accept-terms and --use-case.\n" }`.
  - If `can_prompt && (accept_terms != true || use_case is absent)`: prompt via `tty.ask` for `use_case` (when absent; invalid choice exits `1` on `stderr`), optional `project_description` (EOF exits `1` with `Request canceled.`), and Terms acceptance (`y` or `yes`, only when `accept_terms != true`; declining exits `1` with `Terms acceptance is required to request access.`).
  - Build `post_body = { accept_terms: true, terms_version: snapshot.current_terms_version, use_case }`, adding `project_description` when non-empty and `contact_email: normalized_email` when `--email` was supplied.
  - Call `cloud.request` with `{ method: "POST", path: "/v1/accounts/request-access", body: post_body }`. On error return `exit_code: 1`, `stdout: ""`, and service error on `stderr`.
  - Let `snapshot` be the response body. If `email` was absent, `can_prompt == true`, `snapshot.status == "pending"`, and `snapshot.has_contact_email == false`, run the optional interactive contact-email prompt below; if a valid email is entered, call `cloud.request` with `{ method: "POST", path: "/v1/accounts/request-access", body: { contact_email: normalized } }`. If that follow-up `POST` fails, render the created `snapshot` to `stdout`, write the service error to `stderr`, and exit `1`. Otherwise replace `snapshot` with the updated body and mark `contact_email_saved = (snapshot.has_contact_email == true)`.
  - Render `snapshot` and exit `0`.

**Optional interactive contact-email prompt (only when `can_prompt == true` and `has_contact_email == false`):**
Call `tty.ask` with `{ prompt: "Contact email for approval notifications (Enter to skip): " }`.
- If `answer` is `null` (EOF) or blank after trimming: skip without calling `POST`.
- Otherwise validate with `validate_contact_email`. If valid, use `normalized`. If invalid, write `<error>\n` to `stderr` and repeat up to `3` total attempts; if still not valid or canceled, skip cleanly without failing the waitlist request.

**Output rendering:**
- When `json == true`: write `snapshot` serialized as compact JSON followed by `\n` to `stdout`, with zero human prose lines on `stdout` and `stderr: ""`.
- When `json != true`: write `Status: <pending review|not requested|approved|rejected>\n`, optional `Date: <reviewed_at or requested_at>\n`, status guidance (`Check later with \`pdd request-access --status\`.` for `pending`, `Submit with \`pdd request-access\`.` for `not_requested`, `Reason: <rejection_reason>` for `rejected`, or approval guidance for `approved`), plus:
  - When `contact_email_saved == true`: `Contact email saved for approval notifications.\n`
  - When `snapshot.status == "pending"` and `snapshot.has_contact_email == false`: `No contact email on file for approval notices. Add one with \`pdd request-access --email you@example.com\`.\n`

For example: calling `run_request_access` with `{ accept_terms: true, use_case: "personal", json: true, interactive: true }` when `GET` returns `not_requested` and `POST` returns `{ status: "pending", current_terms_version: "2026-01", github_login: "alice", has_contact_email: false }` calls `tty.ask` `0` times, writes the JSON snapshot to `stdout`, leaves `stderr` empty, and exits `0`.
