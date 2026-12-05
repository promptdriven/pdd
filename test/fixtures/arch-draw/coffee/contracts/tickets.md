# Tickets

## Entity map

*Drawn by PDD from [the tables below](#records).*

```mermaid
erDiagram
  Ticket {
    text id
    text drink
    text size
    boolean done
  }
  TicketDone {
    text id
    boolean done
  }
  TicketQueue {
    list waiting
  }
  Ticket }o--|| Order : "id"
  TicketDone }o--|| Ticket : "id"
  TicketQueue }o--|| Ticket : "waiting"
```

## Records

### Ticket

Writer: barista. One accepted drink for the counter to prepare.

| Field | Type | Req | Rules |
|---|---|---|---|
| id | text | yes | Same ID as its accepted [Order](orders.md#order). One ticket per order. |
| drink | text | yes | The drink copied from the linked order. |
| size | text | yes | The size copied from the linked order. |
| done | boolean | yes | False when queued. True after completion. |

## Messages

### TicketDone

The board reports the outcome of a Done action.

| Field | Type | Req | Rules |
|---|---|---|---|
| id | text | yes | The requested [Ticket](#ticket) ID. |
| done | boolean | yes | True when that ticket exists and is done. False when the ID is unknown. |

### TicketQueue

The board displays the current waiting tickets.

| Field | Type | Req | Rules |
|---|---|---|---|
| waiting | list | yes | Each [Ticket](#ticket) has done false. List tickets in queue order. An empty queue is an empty list. |
