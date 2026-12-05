# Coffee pickup barista board

Show the drinks waiting at the counter and let the barista mark each one done. The board alone changes tickets. The server converts completed tickets into Ready orders.

## Dependencies

- [Who writes what](../../contracts/world.md#who-writes-what)
- [Order](../../contracts/orders.md#order)
- [Ticket](../../contracts/tickets.md#ticket)
- [TicketDone](../../contracts/tickets.md#ticketdone)
- [TicketQueue](../../contracts/tickets.md#ticketqueue)

## Storage

Use the shared pickup key-value store through `shop.load` and `shop.save`. Load with a text `key` and use the list returned as `value`. Save with that `key` and the full replacement list as `value`. Saves return the saved list as `value`. Read `orders` and `tickets`. Write only `tickets`. Always read the current world.

## Operations

| Operation | Input | Result | Calls |
|---|---|---|---|
| refresh | Empty object | Integer `added` counting newly queued tickets | shop.load, shop.save |
| render | Open object `state`, default empty | `state`, text `html`, and `waiting` from TicketQueue | shop.load |
| handle_event | Open object `state` and button `event` | `state`, text `html`, `waiting`, and `completion` containing TicketDone or null | shop.load, shop.save |

### refresh

Read orders and tickets. Visit Ordered orders in saved order. For each whose ID is absent from all tickets, append a ticket with the same ID, drink, and size and with `done` false. Keep existing tickets, including completed ones. Save the full list once when it changed. Return the number added.

### render

Return the input state and waiting tickets in queue order. Show a card for every waiting ticket. In each card use `span#drink-<id>` for the drink as stored and `span#size-<id>` for the size as stored. Use a button with ID `done-<id>`, name `done`, and label Done. When the queue is empty, show `p#empty-queue` with “No waiting tickets” and a button with ID `open-phone`, name `open-phone`, and label “Back to phone” for the journey preview. Escape data when rendering HTML.

### handle_event

A button event has text `kind`, text `target`, and optional `value`. When kind is `button` and target begins with `done-`, remove that prefix to obtain the ticket ID. Change the matching waiting ticket to done and save the list once. A matching completed ticket returns true with no save. An unknown ID returns false with no save. Return the ID and outcome as `completion`, then the updated board as in render. For other actions, return null completion and the current board with no save.

## Appearance

Use these relational examples for the counter board. Keep the queue readable from a distance and place Done beside the ticket it completes.

![Waiting queue](../../views/barista-waiting__stacked.ui.svg)
![Empty queue](../../views/barista-empty__stacked.ui.svg)
