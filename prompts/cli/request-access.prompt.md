# Request access from the terminal

Own the command behavior used by the Rust default and JS fallback for `pdd request-access`. Bind the same decision contract to the Rust CLI parser/dispatch and Accounts client and the JS command catalog/dispatch and Accounts client. Preserve existing command behavior and credentials handling.

## Dependencies

- [Accounts access wire contract](contracts/request-access.md)

## Domain decisions

| Invocation | Behavior |
| --- | --- |
| `pdd request-access` | In a terminal, identify the verified GitHub login, ask for intended use case and optional project description, show the Terms URL and current version, then ask for explicit assent with default No. |
| `pdd request-access --accept-terms --use-case business` | Send using the existing GitHub credential with explicit assent to the current version. With these flags, do not prompt or open a browser. |
| `pdd request-access --status` | Authenticate and read only. Print the status and applicable date or rejection reason for the caller. |
| `pdd request-access --wait` | Read only. While pending, poll until approved, rejected, interrupted, or timed out. Report no request immediately and show the submit command. |

`--use-case` accepts `personal`, `business`, `research` or `enterprise`. Reject unknown or duplicate options, missing or invalid use case values, simultaneous status and wait, and write flags combined with status or wait before making an Accounts call. In noninteractive mode require both write flags on a submission and never consume redirected stdin as assent. In interactive mode blank, EOF or refusal aborts without POST. A credentials error suggests `gh auth login` and opens no browser. Reuse existing GitHub token resolution and redaction.

A submission reads the current version before presenting or applying assent. For an existing pending, approved or rejected record, show its status without creating or reopening it. Only a POST success with a pending snapshot can report a new request accepted for review. On stale version or ambiguous write outcome, show how to check status and retry with fresh assent as applicable. Do not declare approval until the service reports it. Use `pdd test` and direct prompt execution after approval. The released CLI already retired `pdd simulate`; keep that removal.

Use a 15-second pending poll interval, a 10-minute local deadline and Ctrl+C cancellation. Use a 65-second transport timeout without retry for each Accounts request to allow for a waitlist function cold start. Cap each poll by the remaining wait deadline. A service error ends the poll with a distinct error, without replacing the last known server status. Use 0 for a successful submission or status read, and for a wait that reaches approval. Use 1 for refusal, missing credentials, service errors, wait timeout, or wait ending with rejected or no request. Use 2 for invalid arguments or missing noninteractive write flags and 130 for an interrupted wait. Show rejected reason when present; output plain newline-terminated text.

When any hosted runtime HTTP refusal identifies a PDD Cloud enrollment gate, direct an applicant without a request to `pdd request-access` and a pending or rejected applicant to `pdd request-access --status`. Preserve refusal exit semantics and distinguish a service outage or unrelated denial from enrollment. When the runtime only gives the existing generic enrollment refusal, point to `pdd request-access` without inferring an individual status. Document the command in help and the PDD skill for terminal and agent use.

## Setup offer

`pdd setup` offers the waitlist so a new user does not need to know this command. Run the offer only when setup is not `--update` or `--yes` and both stdin and stdout are terminals; otherwise do nothing. Print `Checking PDD Cloud access...`, then read the caller status with a 30-second timeout. For approved print `PDD Cloud access: approved.`; for pending print `PDD Cloud access: pending review. Check with pdd request-access --status.`; for rejected print `PDD Cloud access: not approved.`, the reason line when present, and `Update your request at https://promptdriven.ai/access.` For not requested print `Join the PDD Cloud waitlist as @LOGIN.`, the Terms URL with the current version, and `Privacy Policy: https://promptdriven.ai/privacy-policy`, then ask `Join and accept the Terms? [y/N] `. Only `y` or `yes` continues; anything else prints `Skipped. Join later with pdd request-access.` Then ask `Intended use case [personal/business/research/enterprise] (personal): `; blank means personal, EOF skips, and an unknown value prints `Skipped. Choose personal, business, research, or enterprise with pdd request-access.` On assent, submit the current Terms version and use case, then print `You're on the PDD Cloud waitlist. We review every request by hand.`, `Check anytime with pdd request-access --status.` and `Say hi on Discord: https://discord.gg/Yp4RTh8bG7`. A credentials error prints `To join the PDD Cloud waitlist, sign in with gh auth login, then run pdd request-access.`; any other failure prints `Could not reach PDD Cloud. Join the waitlist later with pdd request-access.` All offer output goes to stdout, and the offer never changes the setup exit code.

## Prompt interpreter interface

`main({ argv, stdin?, interactive? }) -> { exit_code, stdout, stderr }`. `argv` contains command arguments after `request-access`; optional `stdin` is a string, optional `interactive` is a boolean defaulting to false. Inject the caller credential separately from arguments. `access.status({})` returns the caller snapshot and current version; `access.submit({ accept_terms, terms_version, use_case, project_description? })` returns the resulting snapshot or a classified error. The host adapters bind the real GitHub bearer and accounts HTTP port, interactive prompts, and a cancellable clock. Story checks bind synthetic snapshots and never send a write to the live Accounts service.

The public `request-access` route is covered by the catalog's real CLI subprocess test with a loopback Accounts fixture. The test reads an unsubmitted application, sends the current Terms and use case on explicit assent, and reads back the pending application.
