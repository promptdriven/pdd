# Orders checkout

Turn a cart into an order. It charges the cart through billing.

## Dependencies

- [Billing checkout](../billing/checkout.prompt.md)
- [Cart screen](../../views/cart.ui.svg)

## Calls

- [Billing checkout](../billing/checkout.prompt.md): operation `charge`

## Runtime interface

```json
{
  "calls": [
    { "target": "../billing/checkout.prompt.md", "target_operation": "refund" }
  ]
}
```
