# Coffee pickup architecture

## The whole product

*Drawn by PDD from the boundaries in [the product plan](plan.md#boundaries).*

> To be drawn by PDD (W6)

## Inside each part

*Drawn by PDD from the part inventory, prompt links, and record ownership.*

> To be drawn by PDD (W6)

## Saved data

*Drawn by PDD from [who writes what](../contracts/world.md#who-writes-what).*

> To be drawn by PDD (W6)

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
