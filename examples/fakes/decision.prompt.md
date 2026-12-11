# Availability label

Turns an item's availability flag into a short display label, either from a reply already in hand or by asking a supplied service first.

If the label rule and the network call are tangled together, nobody can check the wording without calling a live server. Keeping the rule pure and the service call behind one supplied callback keeps checks fast and predictable.

**In short**
- Starts when a caller passes an availability reply directly, or asks to look up an item id through the service.
- Limits: 2 labels (`Available` or `Unavailable`), at most 1 service call on lookup, and 0 calls when a reply is already supplied.
- When it fails: if the item is not available, the caller gets `Unavailable` and no extra service calls are made.

![Inputs, outputs and dependencies of fakes/decision](decision.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Calls |
|---|---|---|---|
| `decideReply` | `{ reply: { available: boolean } }` | `{ label: text }` | — |
| `doLookup` | `{ id: text }` | `{ label: text }` | `service.lookup` |

Module file: `decision.mjs` exports `decideReply(reply)` and `doLookup(service, id)`.

## External ports

- `service.lookup` takes `{ id: text }` and returns `{ available: boolean }`.

</details>

## Sam checks two books

Sam is checking stock for two titles in the store app. For the first title, her screen already has a reply saying `available` is `false`. She turns that reply into `Unavailable` on the spot without sending a single request. Next, she checks `book-7` through the supplied service. The service receives `book-7` once and answers that it is available, so Sam sees `Available`.

## Turning a reply into a label

### `decideReply`

A caller passes a reply object that says whether an item is available, and gets back the display label. When `reply.available` is `true`, the label is `Available`. When `reply.available` is `false`, the label is `Unavailable`.

**This check is pure and never calls the service or the network.** It returns `{ label }` directly from the supplied reply.

For example: passing `{ reply: { available: false } }` returns `{ label: "Unavailable" }` and records 0 requests to the service.

### `doLookup`

A caller passes an item `id` and gets back the display label from the supplied service's answer. The lookup asks `service.lookup` once with `{ id }` and applies the exact same label rule as `decideReply` to the answer.

**The supplied service callback is the only outside call this module ever makes.** It never opens a live network connection of its own.

For example: Sam calls `doLookup` with `{ id: "book-7" }`. The service receives `{ id: "book-7" }` once and replies `{ available: true }`, so Sam gets `{ label: "Available" }`.
