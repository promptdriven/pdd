from shop.db import query


def reserve(sku, qty):
    rows = query("select stock from items where sku = ?", [sku])
    if not rows or rows[0]["stock"] < qty:
        raise ValueError("OUT_OF_STOCK")
    query("update items set stock = stock - ? where sku = ?", [qty, sku])
