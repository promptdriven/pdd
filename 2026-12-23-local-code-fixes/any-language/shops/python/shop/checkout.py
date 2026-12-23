from shop.inventory import reserve
from shop.pricing import quote


def checkout(cart):
    for line in cart["lines"]:
        reserve(line["sku"], line["qty"])
    return {"total": quote(cart["lines"])}
