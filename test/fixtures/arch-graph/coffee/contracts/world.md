# Shared pickup data

The [seed](seed-world.json) supplies one shop menu and an empty pickup queue.

## Who writes what

| Key | What it holds | Writer | Readers | How it is written |
|---|---|---|---|---|
| menu | List of [MenuEntry](orders.md#menuentry) records | server | phone, server | The server's menu is initialized by the seed for this demo. |
| order_requests | List of [OrderRequest](orders.md#orderrequest) records | phone | phone, server | Append a request when the customer orders. |
| orders | List of [Order](orders.md#order) records | server | phone, server, barista | Record a decision and advance an accepted order when its ticket is done. |
| tickets | List of [Ticket](tickets.md#ticket) records | barista | server, barista | Append a ticket for an accepted order and mark it done at the counter. |

## Contract files

| File | Records and messages |
|---|---|
| [Orders](orders.md#records) | Menu entries, requests, orders, and the customer's status view. |
| [Tickets](tickets.md#records) | Waiting and completed tickets and the completion message. |
