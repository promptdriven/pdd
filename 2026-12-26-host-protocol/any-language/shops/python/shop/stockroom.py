from shop.db import query
from shop.errors import OutOfStock


def take(sku, qty):
    rows = query("select stock from items where sku = ?", [sku])
    if not rows or rows[0]["stock"] < qty:
        raise OutOfStock(sku)
    query("update items set stock = stock - ? where sku = ?", [qty, sku])
