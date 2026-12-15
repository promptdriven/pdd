# Item detail screen

Pocket lets a developer answer the coding agents on their computers from a phone, and this screen shows one note from an agent and sends the developer's answer: a chat reply, or Allow once or Deny for one exact command.

**Why:** A chat reply must never approve a command. A double tap on weak signal must never send an action twice.

## Appearance

Fidelity: **Relational**

![Pocket live agent question reply](views/question__detail.ui.svg)

![Pocket single-use command permission](views/permission__detail.ui.svg)

![Inputs, outputs and dependencies of phone/item-detail](item-detail.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Controls

| Control | Tag#id | Takes | Returns | Calls |
|---|---|---|---|---|
| Reply form | `form#reply-form` | `submit` with `reply_text` | `state.draft_reply`, `state.pending_action_id`, `state.delivery_status`, `state.retry_locked`, `state.notice` | `dispatch.submit_action` |
| Send | `button#send-reply` | `click` | submits the reply form | — |
| Allow once | `button#allow-once` | `click` | `state.pending_action_id`, `state.delivery_status`, `state.retry_locked` | `dispatch.submit_action` |
| Deny | `button#deny` | `click` | `state.pending_action_id`, `state.delivery_status`, `state.retry_locked` | `dispatch.submit_action` |
| Check status | `button#check-delivery` | `click` | `state.delivery_status`, `state.retry_locked`, `state.item_status`, `state.notice` | `dispatch.check_delivery` |
| Retry | `button#retry-action` | `click` | `state.delivery_status`, `state.retry_locked` | `dispatch.submit_action` |
| Inbox | `a#back-inbox` | `click` | opens `/inbox` | — |

Display-only: delivery badge `span#delivery-status` shows `state.delivery_status`, notice line `p#notice` shows `state.notice`, exact command `code#exact-command`.

## Screen state

| Field | First value |
|---|---|
| `state.item_id` | the id of the item on screen |
| `state.owner_login` | `"sam-dev"` |
| `state.now` | `"2026-06-01T12:05:00Z"` |
| `state.phase` | the view in use: `"question"` or `"permission"` |
| `state.item_status` | the saved status of the item |
| `state.notice` | `null`, or the first-open text of the notice line |
| `state.draft_reply` | `null` |
| `state.pending_action_id` | `null` |
| `state.delivery_status` | `null` |
| `state.retry_locked` | `true` |

The opening state can give `state.item_id`, `state.owner_login` and `state.now`. Requests to the relay use the last two as the developer's login and the current time.

`state.retry_locked` is `true` while Retry is locked. `state.draft_reply` holds the draft. `state.item_status` holds the item status.

## Shared state

- `attention_items` — `reads` — [AttentionItem](../../contracts/attention.md#attentionitem) records
- `computers` — `reads` — [Computer](../../contracts/computers.md#computer) records

## External ports

- `relay_store.get`
- `dispatch.submit_action` — takes a [PhoneActionRequest](../../contracts/attention.md#phoneactionrequest), returns `{ ok, delivery?, duplicate?, error? }`
- `dispatch.check_delivery` — takes `{ action_id }`, returns `{ ok, delivery, item_status? }`

In these answers, `delivery` is an [ActionDelivery](../../contracts/attention.md#actiondelivery).

## Dependencies

- [Computer](../../contracts/computers.md#computer)
- [AttentionItem](../../contracts/attention.md#attentionitem)
- [ActionDelivery](../../contracts/attention.md#actiondelivery)
- [PhoneActionRequest](../../contracts/attention.md#phoneactionrequest)

</details>

## What the developer sees

An item is a note from one agent that needs the developer. The screen sends the developer's answer to the relay, which is Pocket's server, and the relay passes it on to the computer.

The screen shows one [item](../../contracts/attention.md#attentionitem) of the signed-in developer. When no item is chosen, it shows the developer's first `Open` item. For every item it shows the agent, the repository, the computer, whether that computer is online, and the masked preview. Masked means that the computer has already replaced secrets such as API keys.

The screen has two views, and an item gets exactly one of them.

- **The permission view** is for an item of the kind `permission`, which is a request to run one command. It shows the exact command, two separate buttons, **Allow once** and **Deny**, and a note that neither choice saves an always-allow rule. It never shows a reply box, and it has no control to always allow.
- **The question view** is for every other item. It shows the agent's question, a reminder that a chat reply never grants permission for a command, and a reply box with **Send**. It never shows **Allow once** or **Deny**.

A delivery badge and a notice line start with no text. In two cases the developer cannot act here, and the notice line says why from the start.

- **The action is unclear, or the item is `TerminalOnly`.** The two go together: the computer cannot show the exact command, and the inbox badge reads `Computer only`. The screen shows no **Allow once** and no **Deny**. The notice reads `Unclear action — review and approve on <computer_name>.`, for example `Unclear action — review and approve on sam-macbook.` Opening such an item sends nothing to the relay.
- **The computer is `Offline` or `Disconnected`.** The reply box and the buttons are disabled. The notice reads `<computer_name> is Offline. Wait for it to reconnect.`

## One action, one id

The first **Send**, **Allow once** or **Deny** gives the action its id: `act-` and then the item id, for example `act-item-q-101`. Every later send and every retry uses the same id. So the relay can tell a repeat from a new action, and a double tap never runs twice.

## Sending a chat reply

**Send** with a reply that is not blank sends the trimmed text to the relay as a chat reply. The screen keeps the trimmed text as the draft. The delivery badge reads `Checking delivery`, and **Retry** is locked. Retry is the button that sends the same action again.

- A blank reply sends nothing. The notice reads `Write a reply before sending.`
- **Send** while the badge reads `Checking delivery` or `Delivered` sends nothing. That stops a double tap.

## Allowing or denying a command

**Allow once** or **Deny** on a clear command request that is still `Open` sends that one decision to the relay. A decision has no reply text (`null`). The delivery badge reads `Checking delivery`, and **Retry** is locked.

## Checking delivery, and Retry

On weak signal the phone cannot know by itself whether an action arrived. **Check status** asks the relay. **Retry stays locked until the relay confirms that the action was not delivered.**

| The relay says that the delivery is | Badge | Retry | Item status | Notice |
|---|---|---|---|---|
| `Delivered` | `Delivered` | locked | `Answered` after a reply, `Allowed` after Allow once, `Denied` after Deny, or the status that the relay sends | no change |
| `Already answered`, because the developer answered at the desk first | `Already answered` | locked | `AnsweredAtDesk` | `Already answered at your desk. Your draft text was kept.` |
| `Failed`, and the item is still `Open` | `Failed` | unlocked | no change | `Not delivered — tap Retry to try again.` |

A check never changes the draft. After a failure or a desk answer, the developer still has the text that they wrote.

A tap on an unlocked **Retry** sends the same action again. It has the same id, and it carries the kept draft as the reply text, or the same decision. The badge goes back to `Checking delivery`, and **Retry** locks again. A tap on a locked **Retry** does nothing and sends nothing.

**Inbox** goes back to the inbox screen.
