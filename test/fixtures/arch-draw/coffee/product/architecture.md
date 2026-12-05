# Coffee pickup architecture

## The whole product

*Drawn by PDD from the parts in [map.md](map.md#parts) and the Boundaries table in [plan.md](plan.md#boundaries).*

```mermaid
flowchart LR
  p_barista["barista"]
  p_phone["phone"]
  p_server["server"]
  p_phone --> p_server
  p_server --> p_barista
```

| Part | What it is | Prompts | Saved keys | Calls |
|---|---|---|---|---|
| [barista](#barista) | The counter screen for waiting tickets. | 1 | 1 | — |
| [phone](#phone) | The customer screen for the menu and pickup status. | 1 | 1 | [server](#server) |
| [server](#server) | The headless shop service that validates requests and tracks orders. | 1 | 2 | [barista](#barista) |

## Inside each part

*Drawn by PDD from the parts in [map.md](map.md#parts), the Boundaries table in [plan.md](plan.md#boundaries) and [who writes what](../contracts/world.md#who-writes-what).*

### barista

The counter screen for waiting tickets.

```mermaid
flowchart LR
  subgraph callers["called by"]
    in_server["server"]
  end
  part["barista · 1 prompt"]
  subgraph writes["writes · nobody else does"]
    k_tickets[("tickets")]
  end
  callers --> part
  part --> writes
```

| Link | Parts and records |
|---|---|
| Called by | [server](#server) |
| Calls | — |
| Writes | [tickets](../contracts/tickets.md#ticket) |

| Prompt | What it does |
|---|---|
| [board](../prompts/barista/board.prompt.md) | Show the drinks waiting at the counter and let the barista mark each one done. |

### phone

The customer screen for the menu and pickup status.

```mermaid
flowchart LR
  part["phone · 1 prompt"]
  subgraph writes["writes · nobody else does"]
    k_order_requests[("order_requests")]
  end
  subgraph callees["calls"]
    out_server["server"]
  end
  part --> writes
  part --> callees
```

| Link | Parts and records |
|---|---|
| Called by | — |
| Calls | [server](#server) |
| Writes | [order_requests](../contracts/orders.md#orderrequest) |

| Prompt | What it does |
|---|---|
| [phone](../prompts/phone/phone.prompt.md) | Show the shop menu and the latest pickup status in this single-customer preview. |

### server

The headless shop service that validates requests and tracks orders.

```mermaid
flowchart LR
  subgraph callers["called by"]
    in_phone["phone"]
  end
  part["server · 1 prompt"]
  subgraph writes["writes · nobody else does"]
    k_menu[("menu")]
    k_orders[("orders")]
  end
  subgraph callees["calls"]
    out_barista["barista"]
  end
  callers --> part
  part --> writes
  part --> callees
```

| Link | Parts and records |
|---|---|
| Called by | [phone](#phone) |
| Calls | [barista](#barista) |
| Writes | [menu](../contracts/orders.md#menuentry), [orders](../contracts/orders.md#order) |

| Prompt | What it does |
|---|---|
| [server](../prompts/server/server.prompt.md) | Keep the shop's order decisions and pickup status. |

## Saved data

*Drawn by PDD from [who writes what](../contracts/world.md#who-writes-what).*

```mermaid
flowchart LR
  w_barista["barista"]
  w_phone["phone"]
  w_server["server"]
  subgraph f_contracts_orders_md["contracts/orders.md"]
    k_menu[("menu")]
    k_order_requests[("order_requests")]
    k_orders[("orders")]
  end
  subgraph f_contracts_tickets_md["contracts/tickets.md"]
    k_tickets[("tickets")]
  end
  w_server --> k_menu
  w_phone --> k_order_requests
  w_server --> k_orders
  w_barista --> k_tickets
```

| Key | Record | Contract | Writer |
|---|---|---|---|
| menu | [MenuEntry](../contracts/orders.md#menuentry) | [orders.md](../contracts/orders.md) | [server](#server) |
| order_requests | [OrderRequest](../contracts/orders.md#orderrequest) | [orders.md](../contracts/orders.md) | [phone](#phone) |
| orders | [Order](../contracts/orders.md#order) | [orders.md](../contracts/orders.md) | [server](#server) |
| tickets | [Ticket](../contracts/tickets.md#ticket) | [tickets.md](../contracts/tickets.md) | [barista](#barista) |

## Journeys

### J1 · Order a latte and pick it up

1. The customer orders a medium latte. The phone app adds an order request to the shared pickup session.
2. The server checks the menu, accepts the request, and records the order as Ordered. The barista refresh picks up the accepted order and creates its waiting ticket.
3. The barista sees the latte and its size, then taps Done. The board records the ticket as done and removes it from the waiting list.
4. The server reads the completed ticket and advances the matching order to Ready. The phone reads that status and shows Ready to the customer.

[J1 acceptance criteria](../user_stories/journeys/J1-coffee-pickup.md)

## Design rules

- The server mediates the exchange between the phone and the barista. Each part reads and writes the keys listed in [who writes what](../contracts/world.md#who-writes-what).
- The server validates a drink and size against the menu before the barista creates a ticket. Refused orders carry a customer-facing reason and stay off the board.
- A request, its order, and its ticket share an ID. Replaying a refresh or a completion preserves that relationship and leaves other orders intact.
- Pickup supports Ordered, Ready, and Refused. Q1 in the [product map](map.md#questions) records the cancellation decision.
