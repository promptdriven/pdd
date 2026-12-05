# Coffee pickup: plan

Through: prompt-pr

## Boundaries

| From | To | What crosses | Contract |
|---|---|---|---|
| phone | server | OrderRequest and Order through shared pickup data | [OrderRequest](../contracts/orders.md#orderrequest), [Order](../contracts/orders.md#order) |
| server | barista | Order accepted for pickup, then a completed Ticket | [Order](../contracts/orders.md#order), [Ticket](../contracts/tickets.md#ticket) |

The preview uses one seeded pickup session. A handler chain orders the steps across parts. Each part reads and writes its own side of the exchange through shared world data.

## Runs

| Run | Part | Slice | Stories | Needs |
|---|---|---|---|---|
| server-1 | server | 1 | S01, S02, S03, S04 | |
| phone-1 | phone | 1 | P01, P02, P03, P04 | server-1 |
| barista-1 | barista | 1 | B01, B02, B03, B04 | server-1 |
| pickup-journey | all | 1 | J1 | server-1, phone-1, barista-1 |

## After every tap

After **Order** on the phone or **Done** on the board, run these steps.

1. Run [process_orders](../prompts/server/server.prompt.md#process_orders) to accept new requests and apply completed tickets.
2. Run [refresh](../prompts/barista/board.prompt.md#refresh) to create any newly accepted tickets.
3. Render the destination screen from the updated world.

The journey preview opens on the phone. Order shows the server’s decision on the phone, and Done displays the empty queue. **Open pickup board** and **Back to phone** only switch screens.

## Prompts

| Part | Prompt | Entry |
|---|---|---|
| phone | [Phone](../prompts/phone/phone.prompt.md) | Render the menu and take orders. |
| server | [Shop server](../prompts/server/server.prompt.md) | Process requests and completions. |
| barista | [Barista board](../prompts/barista/board.prompt.md) | Materialize tickets, render the queue and complete tickets. |
