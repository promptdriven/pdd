# Set saved resets and free credits once

As a developer with several Codex seats, I want one command for the saved-reset choice and one for the end of my free credits, so that I set them once and do not think about them again.

## Acceptance criteria

1. **one-switch** Maya owns the Codex seats "maya-work" and "maya-home" and borrows "team-seat" from "owner-b". `pdd accounts policy --all --reset-credits auto` sets both owned seats to "auto", prints "Set 2 of 2 owned Codex accounts to auto. Skipped 1 shared account." and exits with code 0. Inspecting `pdd accounts policy` for a seat whose server reply omits `reset_credits_mode` displays "auto" in both text and `--json`, while explicit "manual" and "expiring_only" values stay unchanged. Policy output omits "Daily cap" and "Balance floor" (and JSON omits `max_daily_spend_delta` and `min_balance_floor`), and passing `--daily-cap` or `--balance-floor` exits with code 2 before sending any request.
2. **borrowed-seat** The same report says "team-seat" is "skipped, owned by owner-b", and no request changes that seat.
3. **partial-failure** Cloud answers with HTTP 500 for "maya-home". The report names "maya-home" as failed, says "Set 1 of 2 owned Codex accounts to auto. 1 failed.", and the command exits with code 1. "maya-work" stays set.
4. **free-credits-end** On December 14, 2026 at 12:00 UTC, `pdd accounts policy maya-work --free-credits-until 18d` saves the end as January 1, 2027 at 12:00 UTC, prints "Free credits end:" in local time with countdown ("18d left") and exits with code 0. With "off", the end is removed and the line is gone.
5. **bad-time** `--free-credits-until 2026-12-01` says "the time must be in the future." and `--free-credits-until soon` shows the allowed forms. Both exit with code 2 and send no request.
6. **older-cloud** When Cloud does not return the saved end, the command says "This PDD Cloud does not support --free-credits-until yet. The free credits end was not saved." and exits with code 1.

## What must not change

- The saved-reset choice stays as the owner set it. Without a choice it is "auto".

## Rules to check

- Choosing a mode only saves the choice. Forbidden: using a saved reset while this command runs.
- `--all` never changes another person's seat. Forbidden: a policy request for a borrowed seat.
