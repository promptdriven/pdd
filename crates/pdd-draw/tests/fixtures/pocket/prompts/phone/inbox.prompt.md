# Inbox screen

Pocket lets a developer answer the coding agents on their computers from a phone, and this screen lists the notes that the agents sent, the computers that are offline, and the switches for lock-screen alerts.

**Why:** A tap on an alert or on a card must only open the item. It must never send a reply or approve a command by itself.

## Appearance

Fidelity: **Relational**

![Pocket mobile attention inbox](views/ready__inbox.ui.svg)

![Inputs, outputs and dependencies of phone/inbox](inbox.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Controls

| Control | Tag#id | Takes | Returns | Calls |
|---|---|---|---|---|
| All | `button#filter-all` | `click` | `state.filter` as `"all"` | — |
| Questions | `button#filter-questions` | `click` | `state.filter` as `"question"` | — |
| Permissions | `button#filter-permissions` | `click` | `state.filter` as `"permission"` | — |
| Item card | `button#open-<id>` | `click` | `state.opened_item_id`, `state.status_message` | — |
| Alerts | `button#toggle-alerts` | `click` | `state.show_alert_settings` | — |
| Save alerts | `form#alert-prefs-form` | `submit` with `question`, `permission`, `finished`, `failed` | `state.alert_prefs`, `state.show_alert_settings`, `state.status_message` | `dispatch.set_alert_preferences` |
| Computers | `a#nav-computers` | `click` | opens `/pairing` | — |

`<id>` is the id of the item on that card. Each field of the alert form is `"true"` or `"false"`.

Display-only: status line `p#status` shows `state.status_message`, offline banner `div#offline-banner`.

## Screen state

| Field | First value |
|---|---|
| `state.owner_login` | `"sam-dev"` |
| `state.computers` | the developer's [Computer](../../contracts/computers.md#computer) records, in saved order |
| `state.items` | the developer's [AttentionItem](../../contracts/attention.md#attentionitem) records, in saved order |
| `state.alert_prefs` | the developer's [AlertPreference](../../contracts/attention.md#alertpreference) record |
| `state.filter` | `"all"` |
| `state.opened_item_id` | `null` |
| `state.show_alert_settings` | `false` |
| `state.status_message` | `null`, or the first-open text of the status line |

The opening state can give `state.owner_login`.

## Shared state

- `computers` — `reads` — [Computer](../../contracts/computers.md#computer) records
- `attention_items` — `reads` — [AttentionItem](../../contracts/attention.md#attentionitem) records
- `alert_prefs` — `reads` — [AlertPreference](../../contracts/attention.md#alertpreference) records

## External ports

- `relay_store.get`
- `dispatch.set_alert_preferences` — takes an [AlertPreference](../../contracts/attention.md#alertpreference), returns `{ ok, preferences?, error? }`

## Dependencies

- [Computers screen](pairing.prompt.md)
- [Item detail screen](item-detail.prompt.md)
- [Computer](../../contracts/computers.md#computer)
- [AttentionItem](../../contracts/attention.md#attentionitem)
- [AlertPreference](../../contracts/attention.md#alertpreference)

</details>

## What the developer sees

An item is a note from an agent that needs the developer: a question, a command that needs permission, or the news that a run finished or failed. The relay, which is Pocket's server, holds the items.

The inbox shows one card for each [item](../../contracts/attention.md#attentionitem) of the signed-in developer, in the order in which the relay saved them. A card shows a kind badge, the agent, the repository, the computer and the masked preview. Masked means that the computer has already replaced secrets such as API keys. The badge reads `Question`, `Permission` or `Computer only`. `Computer only` marks an item whose action is unclear, with the status `TerminalOnly`: the developer can handle it only at the computer. A permission card with a clear command also shows the exact command.

An offline banner names each of the developer's computers that is `Offline`, with its last-seen time and its status summary, for example `home-desktop is Offline`. The developer then knows why that computer does not answer.

A status line says what the last action did. It starts with no text. When the developer has no items at all, it starts with `All clear — no agents are waiting on you.`

## Choosing which cards are in view

**All**, **Questions** and **Permissions** filter the list in place. The screen starts on **All**. A filter changes only what is in view, and it changes nothing on the relay. When no item fits the filter, the list area shows the text `All clear — no agents are waiting on you.`

## Opening a card

A tap on a card opens that one item for review. The status line reads `Opened <id> for review`, with the item's id.

**Opening a card never acts.** It sends no reply, no approval and no denial. It changes nothing on the relay and nothing on the item screen.

## Lock-screen alert switches

**Alerts** shows or hides the alert panel. The panel has four switches: questions, permissions, finished runs and failures. **Save alerts** sends the four switches to the relay for this developer's account. The screen then keeps the saved set, closes the panel, and the status line reads `Alert preferences saved.`

**Computers** opens the computers screen.
