# Distinguish live active seats from defaults and pins in pdd accounts

As a developer running multiple coding-agent terminals on one machine, I want `pdd accounts`, `pdd accounts status`, and `pdd accounts whoami` to clearly show which seats are actively running right now versus saved defaults or pins, so that I always know which seat each window is actually using.

## Acceptance criteria

1. **table-distinguishes-active-default-pinned** `render_accounts_table` shows `● active (2)` for `cx-live` (2 live sessions), `◆ default` for `cx-default` (saved default with no live session), and `◆ pinned` for `cl-pin` (saved pinned cooling seat), placing them in the `LOCAL` column without altering `STATUS`.
2. **list-json-keeps-compat-and-adds-live-fields** `pdd accounts list --json` keeps top-level `accounts`, `pending_invites`, `active`, and `list_source: "live"`, adds top-level `live_sessions`, and sets `active_sessions`, `active_pids`, and `selection_state` (`"active"`, `"default"`, `"pinned"`, or `"none"`) on every seat.
3. **status-lists-live-local-sessions** `pdd accounts status` includes a `Live Local Sessions` section showing provider, seat label, PID (`pid 4102`), Herdr pane (`pane pane-7` when known), and mode (`shared` or `pinned`), and `status --json` includes top-level `live_sessions`.
4. **whoami-and-current-report-active-seats-offline** `pdd accounts whoami` and its alias `pdd accounts current` run with `0` Cloud HTTP calls, report current pane context from `PDD_ACTIVE_SEAT` / `HERDR_PANE_ID` (with the live Herdr pane owner beating any pane-less ephemeral child on another seat, and a plain terminal without `HERDR_PANE_ID` never claiming another window's Herdr pane), list active local sessions and saved defaults, support `--provider` and `--json`, and reject invalid `--provider` with exit `2`.

## Rules to check

- `pdd accounts whoami` and `pdd accounts current` never call PDD Cloud (`accounts_cloud.list` = `0`, `http.accounts_request` = `0`). Forbidden: printing raw tokens or changing `STATUS` away from seat health states.
