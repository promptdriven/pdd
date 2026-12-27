from shop.coupon import redeem
from shop.errors import OutOfStock
from shop.pricing import quote
from shop.stockroom import take


def fill(lines):
    missing = []
    for line in lines:
        try:
            take(line["sku"], line["qty"])
        except OutOfStock:
            missing.append(line["sku"])
    return missing


def discounted(lines):
    return quote(lines) - redeem()
