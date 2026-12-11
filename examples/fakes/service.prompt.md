# Service lookup

Forwards an item id to a supplied service callback and hands back its label unchanged.

Direct network calls inside a module make tests flaky and slow, and hide whether the right id was sent. Passing every call through one supplied callback keeps network access outside the module and lets tests check the exact forwarded id.

**In short**
- Starts when a caller looks up an item by its text id.
- Limits: 1 forwarded call per lookup, passing `{ id }` unchanged and returning `{ label }` unchanged.
- When it fails: if the caller sends the wrong id, the recorded call argument exposes the mismatch without needing a live server.

![Inputs, outputs and dependencies of fakes/service](service.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Calls |
|---|---|---|---|
| `lookup` | `{ id: text }` | `{ label: text }` | `service.lookup` |

Module file: `service.mjs` exports `lookup(service, id)`.

## External ports

- `service.lookup` takes `{ id: text }` and returns `{ label: text }`.

</details>

## Sam forwards one lookup

Sam wants to check the status label for `book-7` without hitting a live server. Her test supplies a service callback that records each request and answers `Available`. She asks for `book-7`. The lookup forwards `{ id: "book-7" }` to the callback once and hands back `Available` unchanged.

## Forwarding to the service

### `lookup`

A caller passes an item `id` and gets back `{ label }` from the supplied service. The operation calls `service.lookup` once with `{ id }` unchanged and returns its `{ label }` unchanged.

**The supplied callback owns all network access, and this module never calls a network API directly.** In deterministic tests the callback can return a fixed reply regardless of `id`. The exact recorded arguments prove forwarding rather than a live service response.

For example: when the callback replies `{ label: "Available" }`, calling `lookup` with `{ id: "book-7" }` records `{ id: "book-7" }` once and returns `{ label: "Available" }`.
