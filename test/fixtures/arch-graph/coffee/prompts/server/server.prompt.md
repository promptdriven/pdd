# Coffee pickup server

Keep the shop's order decisions and pickup status. The server owns order validation and status changes. It runs headlessly between the two screens.

## Dependencies

- [Who writes what](../../contracts/world.md#who-writes-what)
- [MenuEntry](../../contracts/orders.md#menuentry)
- [OrderRequest](../../contracts/orders.md#orderrequest)
- [Order](../../contracts/orders.md#order)
- [OrderView](../../contracts/orders.md#orderview)
- [Ticket](../../contracts/tickets.md#ticket)

## Storage

Use the shared pickup key-value store through `shop.load` and `shop.save`. Load with a text `key` and use the list returned as `value`. Save with that `key` and the complete replacement list as `value`. Saves return the saved list as `value`. Read `menu`, `order_requests`, `orders`, and `tickets`. Write only `orders`. Keep the seeded menu fixed for this preview.

## Operations

| Operation | Input | Result | Calls |
|---|---|---|---|
| process_orders | Empty object | Integers `accepted`, `refused`, and `readied` counting changes this call | shop.load, shop.save |
| order_status | Text `id` | `order` containing an OrderView or null | shop.load |

### process_orders

Read all four keys afresh. Process requests in insertion order. An ID already in orders keeps its existing order. For each new ID, copy its ID, drink, and size into one order. Accept only when the menu contains the exact drink and size pair. Use status Ordered and null reason for an accepted order. Use status Refused and reason `Unknown drink or size` for a refused order.

After recording the decisions, advance each Ordered order that has a matching ticket whose `done` is true to Ready. Keep the same ID, drink, size, and null reason. A completion for another ID leaves the order unchanged. Ready and Refused are terminal. Save the full orders list once if it changed. Return all three counts, with zero for categories that did not change.

### order_status

Read orders and find the requested ID. Return that order's ID, status, and reason in `order` as an OrderView. For an unknown ID, return null in `order`. This operation is read-only.
