---
kind: native-only
reason: Outbound HTTPS/WebSocket client daemon, OS PTY and Herdr session attachment for supported terminal agents, OS keyring token storage, and interactive CLI pairing flow.
---

# Computer daemon and `pocket-agent` command

Pocket lets a developer answer the coding agents on their computers from a phone, and this background program on each computer connects those agents to the relay, which is Pocket's server.

**Why:** This program runs inside the developer's own machine. So it must touch only the supported coding agents, open no door from the outside, and keep its one credential where other programs cannot read it.

![Inputs, outputs and dependencies of agent/host-daemon](host-daemon.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Commands

| Command | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `pocket-agent pair --relay <https-url>` | the relay URL | the computer name and a 6-digit code on screen, and one pairing token in the OS keyring | `exit 2` | `pairing.issue_code` on the relay |
| `pocket-agent daemon --relay <https-url>` | the relay URL and the stored pairing token | [AttentionPublishMessage](../../contracts/attention.md#attentionpublishmessage) and [DeliveryOutcomeMessage](../../contracts/attention.md#deliveryoutcomemessage) messages for the relay | `exit 1`, `exit 2` | `session-bridge.publish_attention`, `session-bridge.deliver_action`, `session-bridge.mark_answered_locally`; `dispatch.ingest_attention` and `dispatch.record_delivery_result` on the relay |

## Shared state

- `agent_sessions` — `r/w` — [AgentSession](../../contracts/attention.md#agentsession) records
- `agent_audit` — `r/w` — [LocalActionLog](../../contracts/attention.md#localactionlog) records

## Port bindings

- `local_store.get`
- `local_store.put`

## Dependencies

- [Local agent session bridge](session-bridge.prompt.md)
- [AgentSession](../../contracts/attention.md#agentsession)
- [LocalActionLog](../../contracts/attention.md#localactionlog)
- [AttentionPublishMessage](../../contracts/attention.md#attentionpublishmessage)
- [DeliveryOutcomeMessage](../../contracts/attention.md#deliveryoutcomemessage)

</details>

## Pairing the computer, one time

**The developer runs `pocket-agent pair --relay <https-url>` once on each computer**: macOS, Windows or Linux, also a cloud VM. The command detects the host name and the operating system, and it asks the relay for a setup code with `POST /api/agent/pair-code`. It prints the computer name and the 6-digit code, and it says that the code expires in 10 minutes. Then it asks the relay until the developer has confirmed the pairing on the phone.

The relay then gives the computer one pairing token. **The command stores it only in the keyring of the operating system**: Keychain, Credential Manager or Secret Service.

## Staying connected, outbound only

**`pocket-agent daemon --relay <https-url>` keeps the computer reachable.** It opens one WebSocket to `GET /agent/connect` on the relay and shows the stored token. **It listens on no inbound port** and needs no VPN. It sends a heartbeat every 30 seconds. After a drop it reconnects by itself and waits longer after each failed try, from `1s` to `30s`.

## Which sessions the daemon touches

The daemon watches a PTY or Herdr session only when the program in it is a supported coding agent (`codex`, `claude`, `agy`, `cursor`, `gemini`) or a PDD issue run.

**It never opens, lists or reads** ordinary shell tabs (`bash`, `zsh`, `fish`, `cmd`, `powershell`), shell history files, local editors, or third-party API keys and SSH keys.

An agent that was already running before `pocket-agent pair` needs one restart before the daemon can attach to it.

## How the daemon drives the bridge

The session bridge holds the rules for what may leave the computer and come back. The daemon calls it at three moments:

- **A supported agent asks a question or wants permission.** The daemon calls `session-bridge.publish_attention` and sends the masked [message](../../contracts/attention.md#attentionpublishmessage) from the bridge on to the relay.
- **A phone action arrives from the relay.** The daemon calls `session-bridge.deliver_action`. If the outcome is `Delivered`, it types the exact single reply line, or the single allow or deny keystroke, into that agent's session. Then it sends the outcome to the relay as a [DeliveryOutcomeMessage](../../contracts/attention.md#deliveryoutcomemessage).
- **The developer answers in the local terminal first.** The daemon calls `session-bridge.mark_answered_locally`.

The daemon also provides the bridge's storage. `local_store.get` and `local_store.put` read and write one local state file (JSON or SQLite) that holds `agent_sessions` and `agent_audit`. The file is in the user's local state directory with `0600` permissions, and a process-local mutex protects it.

## When something fails

The daemon never guesses after a failure. It stops, or it reports `Failed` to the relay.

| What happens | What the daemon does |
|---|---|
| the relay URL is not HTTPS, outside explicit `localhost` development mode | stops with `exit 2`, before any network call |
| the OS keyring has no pairing token | stops with `exit 1` and tells the developer to run `pocket-agent pair` |
| the relay answers `401` or `403` because the computer was disconnected | stops reconnecting cleanly, wipes the revoked token from the keyring, and stops with `exit 1` |
| the bridge says no with `terminal_only` | types nothing, and reports `Failed` with the reason `Handle this action on your computer.` |
| the write to the agent's session fails, or the agent has exited | reports `Failed` and marks the local session closed. It does not retry blindly. |

## Checks on a real host

Run these on a real machine, without mocks.

1. `pocket-agent pair` against a local `pocket-relay`: the 6-digit code prints cleanly, the pairing confirms from the browser, and the OS keyring holds only the Pocket pairing token.
2. One ordinary `bash` tab and one `claude` process under the daemon: `bash` never appears in `agent_sessions` or in an outbound message, and a `claude` prompt with the dummy string `sk-test12345` arrives at the relay with `[REDACTED]`.
3. Close the local relay socket and start it again: the daemon reconnects outbound by itself and opens no inbound port.
