# Relay alerts and delivery tracking

Pocket lets a developer answer the coding agents on their computers from a phone, and this module of its server, the relay, holds the agents' notes and follows each phone answer until the computer confirms it.

**Why:** Phone signal drops in the middle of a tap, and people tap twice. So an action must never run twice, and a chat reply must never count as approval of a command.

![Inputs, outputs and dependencies of relay/dispatch](dispatch.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `ingest_attention` | [AttentionPublishMessage](../../contracts/attention.md#attentionpublishmessage) | `{ ok, item?, notify?, notification_preview?, error? }` | `unknown_computer`, `unsupported_agent`, `invalid_kind`, `empty_preview`, `missing_command` | `world_store.get`, `world_store.put` |
| `submit_action` | [PhoneActionRequest](../../contracts/attention.md#phoneactionrequest) | `{ ok, delivery?, duplicate?, error? }` | `missing_action_id`, `unauthorized`, `not_found`, `computer_offline`, `terminal_only`, `item_closed`, `action_kind_mismatch`, `empty_reply`, `unexpected_reply_text`, `invalid_action_type` | `world_store.get`, `world_store.put` |
| `record_delivery_result` | [DeliveryOutcomeMessage](../../contracts/attention.md#deliveryoutcomemessage) | `{ ok, delivery?, item?, error? }` | `not_found`, `invalid_outcome` | `world_store.get`, `world_store.put` |
| `set_alert_preferences` | [AlertPreference](../../contracts/attention.md#alertpreference) | `{ ok, preferences?, error? }` | `unauthorized` | `world_store.get`, `world_store.put` |

In the answers, `item` is an [AttentionItem](../../contracts/attention.md#attentionitem), `delivery` is an [ActionDelivery](../../contracts/attention.md#actiondelivery) and `preferences` is an [AlertPreference](../../contracts/attention.md#alertpreference).

## Shared state

- `computers` — `reads` — [Computer](../../contracts/computers.md#computer) records
- `attention_items` — `r/w` — [AttentionItem](../../contracts/attention.md#attentionitem) records
- `deliveries` — `r/w` — [ActionDelivery](../../contracts/attention.md#actiondelivery) records
- `alert_prefs` — `r/w` — [AlertPreference](../../contracts/attention.md#alertpreference) records

## External ports

- `world_store.get`
- `world_store.put`

## Dependencies

- [Computer](../../contracts/computers.md#computer)
- [AttentionItem](../../contracts/attention.md#attentionitem)
- [ActionDelivery](../../contracts/attention.md#actiondelivery)
- [AlertPreference](../../contracts/attention.md#alertpreference)
- [AttentionPublishMessage](../../contracts/attention.md#attentionpublishmessage)
- [PhoneActionRequest](../../contracts/attention.md#phoneactionrequest)
- [DeliveryOutcomeMessage](../../contracts/attention.md#deliveryoutcomemessage)

</details>

## What the relay keeps, and never keeps

An item is a note from an agent that needs the developer: a question, a command that needs permission, a finished run or a failed run. The computer has already masked the secrets in its text.

The relay keeps these items, one delivery for each phone action, and each account's alert switches. **It never keeps a chat transcript.** The full terminal text stays on the developer's computer.

Each operation answers yes (`ok: true`) or no (`ok: false` with one code in `error`). A no saves nothing. Blank means missing, `null`, or empty after trimming.

## A computer publishes an item

### `ingest_attention`

**A paired computer reports that a coding agent needs the developer.** The relay saves the report as a new [item](../../contracts/attention.md#attentionitem), last in the list, under the computer's owner and name. It starts as `Open`. An item with an unclear action starts as `TerminalOnly`: the computer cannot show the exact command, so the developer can handle it only at the computer.

The relay says yes and gives back the item. `notify` tells whether the phone should ring, and `notification_preview` is the alert text. The owner's alert switch for this kind of item decides. An account with no saved switches gets every alert.

- Switch on: `notify` is `true`, and the text reads `<agent> · <project> · <computer_name>: <preview>`.
- Switch off: `notify` is `false`, and the text is `null`. The item is still saved.
- A repeated item id: the relay says yes with the saved item, `notify` as `false` and the text as `null`. It saves nothing, so one item never rings twice.

It says no to bad input first, in this order:

- an unknown or `Disconnected` computer → `unknown_computer`
- an agent, then a kind, that an item cannot have → `unsupported_agent`, `invalid_kind`
- a blank preview → `empty_preview`
- a `permission` item with a clear action and a blank command → `missing_command`

## The phone sends a reply or a decision

One [delivery](../../contracts/attention.md#actiondelivery) follows one phone action from the tap to the computer's answer. It starts as `Checking delivery` and ends as `Delivered` or `Already answered`. After `Failed`, the phone's Retry button can send the same action again. **Retry unlocks only after the relay has learned that the action was not delivered.**

### `submit_action`

**The developer sends a chat reply, or taps Allow once or Deny.** The phone sends the same action id again on a double tap or a retry. The relay saves a new action as a delivery in `Checking delivery`, with Retry locked. It says yes and gives back the delivery, and `duplicate: false` tells the phone that the action is new.

Read the table from top to bottom: the first true row gives the answer.

| # | Case | Answer |
|---|---|---|
| 1 | the action id is blank, or else the login is blank | no: `missing_action_id` for the id, `unauthorized` for the login |
| 2 | a retry: this account already sent this action id, the saved delivery is `Failed`, its item is still `Open`, and the item's computer is `Online` | yes, with `duplicate: false` and the saved delivery. It is back in `Checking delivery`, with Retry locked and no reason (`null`). |
| 3 | any other repeat of an action id from this account | yes, with `duplicate: true` and the saved delivery as it is. Nothing is saved, so a double tap starts nothing new. |
| 4 | this account has no item with this id | no: `not_found` |
| 5 | the item's computer is not `Online` | no: `computer_offline` |
| 6 | the item's action is unclear, or the item is `TerminalOnly` | no: `terminal_only` |
| 7 | the item is not `Open` | no: `item_closed` |
| 8 | a `reply` to an item that is not a `question`, or `allow_once` or `deny` on an item that is not a `permission` | no: `action_kind_mismatch` |
| 9 | in this order: a `reply` with a blank text; `allow_once` or `deny` whose reply text is not `null` or missing; any other action type | no: `empty_reply`; `unexpected_reply_text`; `invalid_action_type` |

## The computer reports what happened

### `record_delivery_result`

**The computer reports the outcome of one action.** The relay itself reports `Failed` when it has confirmed that the action did not reach the computer. The relay says yes and gives back the delivery and its item as they now stand.

| Outcome | The delivery | The item |
|---|---|---|
| `Delivered` | `Delivered`, Retry locked, no reason (`null`) | `Answered` after a `reply`, `Allowed` after `allow_once`, `Denied` after `deny` |
| `Already answered` | `Already answered`, Retry locked. The reason is the one in the report, or `Already answered at your desk.` when the report has `null`. The reply text stays, so the phone can keep what the developer wrote. | `AnsweredAtDesk` |
| `Failed` | `Failed`, with the reason in the report. Retry unlocks only if the item is still `Open`. | no change |

A report for a delivery that has already ended changes nothing: the relay says yes with both as they are.

It says no, before anything else, to an unknown action id → `not_found`, and then to any other outcome → `invalid_outcome`.

## The developer chooses which alerts ring

### `set_alert_preferences`

**The developer saves four [alert switches](../../contracts/attention.md#alertpreference): questions, permissions, finished runs and failures.** The new set replaces the old one. The relay says yes and gives back the saved set.

It says no when the login is blank → `unauthorized`.
