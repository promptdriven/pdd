---
kind: native-only
reason: Real HTTPS server, GitHub OAuth cookies and CSRF perimeter, SQLite/Postgres persistence with transactional locking, WebPush transport, OS CSPRNG, and outbound agent WebSocket tunnel termination.
---

# Relay HTTPS server and storage

Pocket lets a developer answer the coding agents on their computers from a phone, and this is the program of its server, the relay, that talks to the phone and the computers and saves the data.

**Why:** This server is the only door between the phone, the computers and the saved data. An unchecked session, a half-saved write or a logged secret here would break every promise that the relay makes.

![Inputs, outputs and dependencies of relay/http-server](http-server.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Routes

| Route | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `POST /api/agent/pair-code` | [PairingIssueRequest](../../contracts/computers.md#pairingissuerequest) | the answer of `issue_code` | `400`, `413`, `503` | `pairing.issue_code` |
| `POST /api/pairing/confirm` | [PairingConfirmRequest](../../contracts/computers.md#pairingconfirmrequest) | the answer of `confirm_pairing` | `400`, `401`, `403`, `409`, `413`, `503` | `pairing.confirm_pairing` |
| `POST /api/computers/:id/revoke` | the computer id in the path | the answer of `revoke_computer` | `401`, `403`, `404`, `503` | `pairing.revoke_computer` |
| `GET /api/inbox` | — | the account's [Computer](../../contracts/computers.md#computer), [AttentionItem](../../contracts/attention.md#attentionitem) and [ActionDelivery](../../contracts/attention.md#actiondelivery) records | `401`, `503` | — |
| `PUT /api/alert-preferences` | [AlertPreference](../../contracts/attention.md#alertpreference) | the answer of `set_alert_preferences` | `400`, `401`, `403`, `413`, `503` | `dispatch.set_alert_preferences` |
| `POST /api/items/:id/action` | [PhoneActionRequest](../../contracts/attention.md#phoneactionrequest) | the answer of `submit_action` | `400`, `401`, `403`, `404`, `409`, `413`, `503` | `dispatch.submit_action`, `dispatch.record_delivery_result` |
| `GET /agent/connect` | WebSocket messages: [AttentionPublishMessage](../../contracts/attention.md#attentionpublishmessage), [DeliveryOutcomeMessage](../../contracts/attention.md#deliveryoutcomemessage) | phone actions for the computer | — | `dispatch.ingest_attention`, `dispatch.record_delivery_result` |

## Shared state

- `pairing_codes` — `r/w` — [PairingCode](../../contracts/computers.md#pairingcode) records
- `computers` — `r/w` — [Computer](../../contracts/computers.md#computer) records
- `attention_items` — `r/w` — [AttentionItem](../../contracts/attention.md#attentionitem) records
- `deliveries` — `r/w` — [ActionDelivery](../../contracts/attention.md#actiondelivery) records
- `alert_prefs` — `r/w` — [AlertPreference](../../contracts/attention.md#alertpreference) records

The five tables, for SQLite and Postgres:

```sql
CREATE TABLE pairing_codes (
  code TEXT PRIMARY KEY,
  computer_name TEXT NOT NULL,
  os TEXT NOT NULL,
  issued_at TEXT NOT NULL,
  expires_at TEXT NOT NULL,
  wrong_tries INTEGER NOT NULL DEFAULT 0,
  status TEXT NOT NULL,
  claimed_by TEXT
);

CREATE TABLE computers (
  id TEXT PRIMARY KEY,
  owner_login TEXT NOT NULL,
  name TEXT NOT NULL,
  os TEXT NOT NULL,
  status TEXT NOT NULL,
  last_seen_at TEXT NOT NULL,
  status_summary TEXT NOT NULL,
  paired_at TEXT NOT NULL,
  from_code TEXT NOT NULL,
  token_hash TEXT NOT NULL
);

CREATE TABLE attention_items (
  id TEXT PRIMARY KEY,
  owner_login TEXT NOT NULL,
  computer_id TEXT NOT NULL,
  computer_name TEXT NOT NULL,
  agent TEXT NOT NULL,
  project TEXT NOT NULL,
  kind TEXT NOT NULL,
  preview TEXT NOT NULL,
  command TEXT,
  unclear_action INTEGER NOT NULL DEFAULT 0,
  status TEXT NOT NULL,
  created_at TEXT NOT NULL
);

CREATE TABLE deliveries (
  action_id TEXT PRIMARY KEY,
  item_id TEXT NOT NULL,
  owner_login TEXT NOT NULL,
  action_type TEXT NOT NULL,
  reply_text TEXT,
  status TEXT NOT NULL,
  retry_locked INTEGER NOT NULL DEFAULT 1,
  reason TEXT,
  updated_at TEXT NOT NULL
);

CREATE TABLE alert_prefs (
  owner_login TEXT PRIMARY KEY,
  question INTEGER NOT NULL DEFAULT 1,
  permission INTEGER NOT NULL DEFAULT 1,
  finished INTEGER NOT NULL DEFAULT 1,
  failed INTEGER NOT NULL DEFAULT 1
);
```

## Port bindings

- `world_store.get`
- `world_store.put`
- `code_gen.next_code`

## Dependencies

- [Relay pairing and computer list](pairing.prompt.md)
- [Relay alerts and delivery tracking](dispatch.prompt.md)
- [PairingCode](../../contracts/computers.md#pairingcode)
- [Computer](../../contracts/computers.md#computer)
- [AttentionItem](../../contracts/attention.md#attentionitem)
- [ActionDelivery](../../contracts/attention.md#actiondelivery)
- [AlertPreference](../../contracts/attention.md#alertpreference)

</details>

## Who may call, and what the server does for them

The relay's rules are in two other modules. `pairing` links computers to accounts, and `dispatch` holds the agents' notes and follows each phone answer. This server hands each request to one of them, with its own UTC time as `now`. It has three kinds of caller.

### A computer in one-time setup

It has no credential yet. So `POST /api/agent/pair-code` needs no sign-in, but it has a rate limit for each IP address.

### The developer's phone

The developer signs in with GitHub (OAuth). The session is in a cookie with `HttpOnly; Secure; SameSite=Lax`. Every phone route that changes something also needs a CSRF header, so that no other web page can act for the developer. Each route runs one operation of `pairing` or `dispatch`. Four routes do more:

- `POST /api/pairing/confirm`: after a yes, the server mints a 256-bit bearer token for the new computer and saves only its SHA-256 hash.
- `POST /api/computers/:id/revoke`: the server then closes any open connection of that computer and deletes its token.
- `GET /api/inbox` gives the account only its own computers, its open and recent masked items, and its deliveries.
- `POST /api/items/:id/action`: when `dispatch.submit_action` answers `duplicate: false`, the server sends the action to the computer over that computer's open connection and waits for its [DeliveryOutcomeMessage](../../contracts/attention.md#deliveryoutcomemessage). When the server has confirmed that the connection dropped, or that no acknowledgement came in time, it records `Failed` itself.

### A paired computer

The computer calls `GET /agent/connect` with `Authorization: Bearer <computer_token>` and upgrades to a WebSocket. **The relay never dials a computer.** While the connection is open:

- The computer is `Online`. Each heartbeat updates its last-seen time. When the connection closes, the computer becomes `Offline`.
- Each [AttentionPublishMessage](../../contracts/attention.md#attentionpublishmessage) goes to `dispatch.ingest_attention`. When the answer has `notify: true`, the server sends a WebPush alert to the phone's lock screen.
- Each DeliveryOutcomeMessage goes to `dispatch.record_delivery_result`.

## What is saved, and what is never saved

The relay alone owns five tables: setup codes, computers, items, deliveries and alert switches. SQLite and Postgres use the same schema, which is in the folded block.

`pairing` and `dispatch` reach the database only through ports that this server provides:

- `world_store.get` and `world_store.put` read and write the five tables, inside one serialized database transaction for each HTTP request or WebSocket message. So no request sees a half-saved state.
- `code_gen.next_code` makes the setup code from the CSPRNG of the operating system: 4 bytes, rejection sampling modulo `1_000_000`, then 6 ASCII digits with leading zeros. So every code is equally likely.

**The server never saves or logs a full chat transcript, an agent sign-in, an API key or an SSH key**, in any table or any log.

## When something fails

Every failure is closed: the caller gets a status, and no partial write stays behind.

| What happens | Status |
|---|---|
| the GitHub session cookie is missing or expired | `401` (`unauthorized`) |
| the CSRF token is missing or invalid on a phone route that changes something | `403` (`csrf_failed`) |
| malformed JSON, or a payload larger than 64 KiB | `400`, or `413` for the size, before `pairing` or `dispatch` runs |
| a no with `not_found` or `unknown_computer` | `404` |
| a no with `invalid_*`, `empty_*`, `missing_*`, `warning_required`, `action_kind_mismatch`, `unexpected_reply_text` or `terminal_only` | `400` |
| a no with `code_expired`, `code_already_used`, `code_locked`, `item_closed` or `computer_offline` | `409` |
| the database lock times out, or database I/O fails | `503`, with no partial write |

A WebPush alert that cannot be sent is not a failure for the caller: the server logs a delivery warning and keeps the saved item.

## Checks on a real host

Run these against the real server, a real database and real sockets, without mocks.

1. Start `pocket-relay serve` against a fresh local SQLite database: the migrations create all five tables, and `POST /api/pairing/confirm` without a session answers `401`.
2. Run a full pairing over local HTTPS: `POST /api/agent/pair-code`, then an authenticated `POST /api/pairing/confirm`, then a WebSocket to `/agent/connect` with the minted bearer token. `computers.status` goes from `Online` to `Offline` when the socket closes.
3. Send two `POST /api/items/:id/action` requests at the same time with the same `action_id`: the database stores one `deliveries` row, and only one message crosses the open connection.
