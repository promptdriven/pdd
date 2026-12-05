# Orders

## Entity map

*Drawn by PDD from [the tables below](#records).*

```mermaid
erDiagram
  MenuEntry {
    text drink
    text size
    integer price_cents
  }
  OrderRequest {
    text id
    text drink
    text size
  }
  Order {
    text id
    text drink
    text size
    text status
    text_or_null reason
  }
  OrderView {
    text id
    text status
    text_or_null reason
  }
  Order }o--|| MenuEntry : "drink"
  Order }o--|| OrderRequest : "id"
  OrderView }o--|| Order : "id"
```

## Records

### MenuEntry

Writer: server. One priced option on the shop menu.

| Field | Type | Req | Rules |
|---|---|---|---|
| drink | text | yes | Lowercase menu name. |
| size | text | yes | Small, Medium, or Large. Each drink and size pair appears once. |
| price_cents | integer | yes | Nonnegative whole US cents. The phone displays 450 as $4.50. |

### OrderRequest

Writer: phone. One drink and size submitted by a customer.

| Field | Type | Req | Rules |
|---|---|---|---|
| id | text | yes | Unique within the pickup session. The phone appends requests in order. |
| drink | text | yes | Submitted name, even when it is unavailable. |
| size | text | yes | Submitted size, even when it is unavailable. |

### Order

Writer: server. The shop's decision and pickup status for one request.

| Field | Type | Req | Rules |
|---|---|---|---|
| id | text | yes | Same ID as its [OrderRequest](#orderrequest). |
| drink | text | yes | Copied from the request. An accepted pair matches a [MenuEntry](#menuentry). |
| size | text | yes | Copied from the request. |
| status | text | yes | Ordered, Ready, or Refused. Only Ordered can advance, and only to Ready. |
| reason | text or null | yes | A short customer-facing explanation for Refused. Null for Ordered and Ready. |

## Messages

### OrderView

The shop returns the customer's current pickup status for a known order.

| Field | Type | Req | Rules |
|---|---|---|---|
| id | text | yes | Identifies the [Order](#order). |
| status | text | yes | The order's current status. |
| reason | text or null | yes | The reason from the same order. |
