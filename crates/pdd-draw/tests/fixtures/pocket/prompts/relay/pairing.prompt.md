# Relay pairing and computer list

Pocket lets a developer answer the coding agents on their computers from a phone, and this module of its server, the relay, gives out the single-use 6-digit setup codes that link a computer to a GitHub account.

**Why:** A linked computer can start work on the developer's other computers. So a guessed code, an old code or the wrong machine must never join an account.

![Inputs, outputs and dependencies of relay/pairing](pairing.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `issue_code` | [PairingIssueRequest](../../contracts/computers.md#pairingissuerequest) | `{ ok, pairing_code?, error? }` | `invalid_computer_name`, `unsupported_os`, `code_unavailable` | `world_store.get`, `code_gen.next_code`, `world_store.put` |
| `confirm_pairing` | [PairingConfirmRequest](../../contracts/computers.md#pairingconfirmrequest) | `{ ok, computer?, error? }` | `unauthorized`, `warning_required`, `invalid_code`, `code_already_used`, `code_locked`, `code_expired`, `computer_mismatch` | `world_store.get`, `world_store.put` |
| `revoke_computer` | [ComputerRevokeRequest](../../contracts/computers.md#computerrevokerequest) | `{ ok, computer?, error? }` | `unauthorized`, `not_found` | `world_store.get`, `world_store.put` |

In the answers, `pairing_code` is a [PairingCode](../../contracts/computers.md#pairingcode) and `computer` is a [Computer](../../contracts/computers.md#computer).

## Shared state

- `pairing_codes` — `r/w` — [PairingCode](../../contracts/computers.md#pairingcode) records
- `computers` — `r/w` — [Computer](../../contracts/computers.md#computer) records

## External ports

- `world_store.get`
- `world_store.put`
- `code_gen.next_code` — takes `{}`, returns `{ code }`

## Dependencies

- [PairingCode](../../contracts/computers.md#pairingcode)
- [Computer](../../contracts/computers.md#computer)
- [PairingIssueRequest](../../contracts/computers.md#pairingissuerequest)
- [PairingConfirmRequest](../../contracts/computers.md#pairingconfirmrequest)
- [ComputerRevokeRequest](../../contracts/computers.md#computerrevokerequest)

</details>

## A setup code works once, for a short time

A [setup code](../../contracts/computers.md#pairingcode) starts as `Pending`. It ends as `Confirmed`, `Expired` or `Locked`, and **an ended code never works again**. So one code links at most one computer.

Each operation answers yes (`ok: true`) or no (`ok: false` with one code in `error`). A no saves nothing, except where the `confirm_pairing` table says so.

### `issue_code`

**One-time setup on a computer asks for a code.** It sends the computer's name and operating system. The relay takes one fresh code from its code generator and saves it, last in the code list. The code works for exactly 10 minutes from the time of the request. The relay says yes and gives back the new code.

It says no when, checked in this order:

- the name is blank after trimming → `invalid_computer_name`
- the operating system is not `macOS`, `Windows` or `Linux` → `unsupported_os`
- the generator's code is not exactly six digits `0` to `9`, or a `Pending` code already has it → `code_unavailable`

### `confirm_pairing`

**The developer confirms the code on their phone.** They send the code, and the computer name and operating system that they checked on screen. They also accept the warning that a linked computer can start work on their other computers.

When everything matches, the code becomes `Confirmed` and keeps the developer's trimmed login. The developer now owns a new [computer](../../contracts/computers.md#computer). It is `Online`, and it has the name and operating system of the code. Its id is `comp-` and then the code, for example `comp-739204`. The relay says yes and gives back the new computer.

Read the table from top to bottom: the first true row gives the answer.

| # | The request fails when | The relay says no with | What is saved |
|---|---|---|---|
| 1 | the login is blank after trimming | `unauthorized` | nothing |
| 2 | the warning is not accepted, which is anything but `true` | `warning_required` | nothing. A forgotten checkbox never costs a try. |
| 3 | no saved code has this value | `invalid_code` | nothing |
| 4 | the code is `Confirmed` | `code_already_used` | nothing |
| 5 | the code is `Locked` | `code_locked` | nothing |
| 6 | the code is `Expired`, or its expiry time is earlier than the time of the request. At its exact expiry time a code still works. | `code_expired` | the code as `Expired` |
| 7 | the trimmed name or the operating system is not equal to the code's | `computer_mismatch` on wrong try 1 and 2, `code_locked` on wrong try 3 | one more wrong try, and on try 3 the code as `Locked` |

Row 7 counts because a wrong name or operating system is a guess. After 3 guesses the code is locked for good, even when a later request has the right details.

## Disconnecting a computer

### `revoke_computer`

**The owner disconnects one of their computers.** The computer becomes `Disconnected`, its summary reads `Disconnected by owner`, and its last-seen time becomes the time of the request. The relay says yes and gives back the updated computer. A disconnected computer can no longer send anything to the developer's phone or receive an answer from it.

Doing it twice changes nothing. A computer that is already `Disconnected` comes back as it is, with a yes.

It says no when, checked in this order:

- the login is blank after trimming → `unauthorized`
- no computer has this id, or the computer belongs to another account → `not_found`

**Another account gets the same answer as for a computer that does not exist.** So nobody can learn that someone else's computer is there.
