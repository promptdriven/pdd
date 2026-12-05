# Coffee pickup phone

Show the shop menu and the latest pickup status in this single-customer preview. The phone app appends order requests. The server records acceptance and readiness.

## Dependencies

- [Who writes what](../../contracts/world.md#who-writes-what)
- [MenuEntry](../../contracts/orders.md#menuentry)
- [OrderRequest](../../contracts/orders.md#orderrequest)
- [Order](../../contracts/orders.md#order)

## Storage

Use the shared pickup key-value store through `shop.load` and `shop.save`. Read a list by calling `shop.load` with its text `key` and use the list returned as `value`. Replace the list by sending `shop.save` the same `key` and the full new list as `value`. Saves return the saved list as `value`. Read only `menu`, `order_requests`, and `orders`. Write only `order_requests`. Read afresh on every invocation.

## Operations

| Operation | Input | Result | Calls |
|---|---|---|---|
| render | Open object `state`, default empty | `state`, text `html`, and text `status` | shop.load |
| handle_event | Open object `state` and button `event` | `state`, text `html`, text `status`, and text or null `id` | shop.load, shop.save |

### render

Build the screen from the current menu and order lists. Return the input state unchanged. Find the last request in insertion order and look up its order by matching ID. Return that order's status or the empty string when there is no decision yet. A newly submitted request with no decision yet displays “Sending order”.

Use one menu row for each priced option and show cents as dollars with two decimals. For the seeded menu, use `span#latte-price` and `span#filter-coffee-price` for the prices, and buttons `order-latte` and `order-filter-coffee` for the Medium options. A decision displays its exact status in `p#pickup-status`. Only a refusal shows its reason in `p#pickup-reason`. When the order is Ordered, also show a button with ID `open-board` and label “Open pickup board” so the reader can switch roles in the preview. Return safe HTML with any data values escaped.

### handle_event

A button event has text `kind`, text `target`, and optional `value`. For kind `button` and target `order-latte` or `order-filter-coffee`, append a request for the corresponding Medium drink. Use ID `order-N`, with N one more than the number of existing requests. Use the same ID for this invocation's returned `id`. Render as above from the saved request and current world. An unsupported action has null ID, renders the current view, and makes no save. The preview calls the server's processing step after the event before the next screen is shown.

## Appearance

Use these relational examples for a narrow menu with a single readable column, warm paper colors, and a strong pickup status. The data comes from the store.

![Menu](../../views/phone-menu__stacked.ui.svg)
![Ordered](../../views/phone-ordered__stacked.ui.svg)
![Ready](../../views/phone-ready__stacked.ui.svg)
![Refused](../../views/phone-refused__stacked.ui.svg)
