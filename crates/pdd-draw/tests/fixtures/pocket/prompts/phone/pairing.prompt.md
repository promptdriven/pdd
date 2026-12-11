# Computers screen

Pocket lets a developer answer the coding agents on their computers from a phone, and on this screen the developer links a computer with its 6-digit setup code, or disconnects one.

**Why:** A linked computer can start work on the developer's other computers. So the screen must not link a machine until the developer has checked its name and operating system and has accepted the warning.

## Appearance

Fidelity: **Relational**

![Pocket mobile pairing screen](views/ready__pairing.ui.svg)

![Inputs, outputs and dependencies of phone/pairing](pairing.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Controls

| Control | Tag#id | Takes | Returns | Calls |
|---|---|---|---|---|
| Pairing form | `form#pair-form` | `submit` with `code`, `computer_name`, `os`, `warning_acknowledged` | `state.pairing_error`, `state.status_message`, `state.computers` | `pairing.confirm_pairing` |
| Link computer | `button#link-computer` | `click` | submits the pairing form | — |
| Disconnect | `button#disconnect-<id>` | `click` | `state.computers`, `state.status_message` | `pairing.revoke_computer` |
| Inbox | `a#nav-inbox` | `click` | opens `/inbox` | — |

The form field `warning_acknowledged` is the text `"true"` when **I understand** is checked. The request to the relay takes `code` as it is, `computer_name` as `expected_computer_name`, `os` as `expected_os`, and the checked warning as the boolean `true`. `<id>` is the id of the computer in that row.

Display-only: status line `p#status` shows `state.status_message`, error line `p#pairing-error` shows `state.pairing_error`.

## Screen state

| Field | First value |
|---|---|
| `state.owner_login` | `"sam-dev"` |
| `state.now` | `"2026-06-01T12:05:00Z"` |
| `state.computers` | the developer's [Computer](../../contracts/computers.md#computer) records, in saved order |
| `state.pairing_error` | `null` |
| `state.status_message` | `null`, or the first-open text of the status line |

The opening state can give `state.owner_login` and `state.now`. Requests to the relay use these two as the developer's login and the current time.

## Shared state

- `computers` — `reads` — [Computer](../../contracts/computers.md#computer) records

## External ports

- `relay_store.get`
- `pairing.confirm_pairing` — takes a [PairingConfirmRequest](../../contracts/computers.md#pairingconfirmrequest), returns `{ ok, computer?, error? }`
- `pairing.revoke_computer` — takes a [ComputerRevokeRequest](../../contracts/computers.md#computerrevokerequest), returns `{ ok, computer?, error? }`

## Dependencies

- [Computer](../../contracts/computers.md#computer)
- [PairingConfirmRequest](../../contracts/computers.md#pairingconfirmrequest)
- [ComputerRevokeRequest](../../contracts/computers.md#computerrevokerequest)

</details>

## What the developer sees

The screen lists the computers of the signed-in developer, and of nobody else. It gets them from the relay, which is Pocket's server. Each row shows one [computer](../../contracts/computers.md#computer): its name, its operating system, a status badge, its status summary and its last-seen time. The badge reads `Online`, `Offline` or `Disconnected`. An offline computer stays in the list with its last-seen time, so the developer sees why it does not answer.

Above the list is the form that links a computer. It asks for the 6-digit code, the computer name and the operating system (`macOS`, `Windows` or `Linux`). It also shows the warning that a linked computer can start work on the developer's other computers, with the checkbox **I understand**.

The screen has two message lines. Both start with no text (`null`).

- **The status line** says what the last action did. When the developer has no computers yet, it starts with `No computers linked yet. Run one-time setup on a computer to get a 6-digit code.`
- **The error line** belongs to the form. It is one line, and it appears next to the control that the error is about.

## Linking a computer

**Link computer** sends the form. The screen checks the form first, in this order. When a check fails, the fields stay as typed and **nothing goes to the relay**.

- **I understand** is not checked → the error line, next to the checkbox, reads `Confirm that you understand a linked computer can start work on your other computers.`
- the code is not six digits → the error line, next to the code field, reads `Enter the 6-digit code shown on your computer.`

A form that passes goes to the relay one time, with what the developer typed, their login and the current time.

**When the relay links the computer**, the new computer joins the end of the list as `Online`. The form empties, and the error line goes back to no text (`null`). The status line reads `Linked <name> (<os>)`, for example `Linked dev-vm-eu1 (Linux)`.

**When the relay says no**, the list does not change. The error line, next to the form, gives the reason:

| The relay's answer | The error line reads |
|---|---|
| `code_expired` | `That code expired. Run setup again on your computer.` |
| `code_locked` | `That code was locked after too many wrong tries.` |
| `computer_mismatch` | `Computer name or OS did not match the setup code.` |
| `code_already_used` | `That code was already used.` |
| `invalid_code` | `Code not found. Check the 6 digits on your computer.` |

## Disconnecting a computer

Each linked computer has a **Disconnect** button in its row. A tap asks the relay to disconnect that one computer, with the developer's login and the current time. When the relay confirms, the row stays in its place and shows what the relay sent back: `Disconnected`, with the summary `Disconnected by owner`. The status line reads `Disconnected <name>`, for example `Disconnected home-desktop`.

**Inbox** opens the inbox screen.
