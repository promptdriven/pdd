# World state index

Shared persistent state across Pocket parts. Every key has exactly one writer; sibling parts read or act through contracts, never by writing another part's keys.

## Who writes what

| Key | What it holds | Writer | Readers | How it is written |
|---|---|---|---|---|
| pairing_codes | List of [PairingCode](computers.md#pairingcode) | relay | relay, phone | Issue a single-use 6-digit code, count wrong tries, or mark it confirmed, expired, or locked. |
| computers | List of [Computer](computers.md#computer) | relay | relay, phone, agent | Add a paired computer, update online or offline status and last-seen time, or mark it disconnected. |
| attention_items | List of [AttentionItem](attention.md#attentionitem) | relay | relay, phone | Save a secret-masked attention item from a computer and update its status after a decision completes. |
| deliveries | List of [ActionDelivery](attention.md#actiondelivery) | relay | relay, phone | Track each phone reply or permission decision by idempotency key (`Checking delivery`, `Delivered`, `Failed`, or `Already answered`). |
| alert_prefs | List of [AlertPreference](attention.md#alertpreference) | relay | relay, phone | Save which lock-screen alert categories a GitHub account turns on or off. |
| agent_sessions | List of [AgentSession](attention.md#agentsession) | agent | agent | Track local supported coding agent sessions, pending questions or permissions, and desk-answer state. |
| agent_audit | List of [LocalActionLog](attention.md#localactionlog) | agent | agent | Append each locally injected chat reply or single-use permission decision. |

## Contract files

- [computers.md](computers.md) — Records: [PairingCode](computers.md#pairingcode), [Computer](computers.md#computer). Messages: [PairingIssueRequest](computers.md#pairingissuerequest), [PairingConfirmRequest](computers.md#pairingconfirmrequest), [ComputerRevokeRequest](computers.md#computerrevokerequest).
- [attention.md](attention.md) — Records: [AttentionItem](attention.md#attentionitem), [ActionDelivery](attention.md#actiondelivery), [AlertPreference](attention.md#alertpreference), [AgentSession](attention.md#agentsession), [LocalActionLog](attention.md#localactionlog). Messages: [AttentionPublishMessage](attention.md#attentionpublishmessage), [PhoneActionRequest](attention.md#phoneactionrequest), [DeliveryOutcomeMessage](attention.md#deliveryoutcomemessage).
