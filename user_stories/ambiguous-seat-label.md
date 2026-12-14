# Choose the intended Cloud seat when labels collide

As a developer who owns and borrows Cloud seats, I want account commands to tell me when a label matches multiple seats, so that I can choose the intended account by ID.

## Acceptance criteria

1. With two Codex seats named `example-seat`, `pdd accounts leave example-seat --provider codex` exits with code `2`, shows `you (acc_owned)` and `owner-b (acc_shared)`, and says `Re-run with the intended account_id.` It sends no leave request.
2. With the same two seats in reverse order, `pdd accounts remove example-seat --provider codex` exits with code `2`, shows `you (acc_owned)` and `owner-b (acc_shared)`, and says `Re-run with the intended account_id.` It sends no delete request.
3. With both seats visible, `pdd accounts leave acc_shared --provider codex` leaves `acc_shared` and prints `Left shared account "example-seat".` The command `pdd accounts remove acc_owned --provider codex` deletes `acc_owned` and prints `Removed account "example-seat".` Both exit with code `0`.
4. With one non-revoked Codex seat named `solo-seat`, `pdd accounts leave SOLO-SEAT --provider codex` leaves that seat, prints `Left shared account "solo-seat".` and exits with code `0`.
5. With one Codex seat and one Claude seat both named `example-seat`, `pdd accounts leave example-seat` exits with code `2`, says `Pass --provider codex or --provider claude.` and sends no leave request.
6. With Codex seats named `Example-Seat` and `example-seat`, `pdd accounts show EXAMPLE-SEAT` exits with code `2`, shows `you (acc_owned)` and `owner-b (acc_shared)`, and says `Re-run with the intended account_id.` It sends no seat detail request.

```pdd-boundary
prompts/cli/accounts-cli.prompt.md
```
