"""Stands in for hosted prompts. Pricing gives 10% off. The word after the script's name changes what pricing calls."""
import json
import sys

mode = sys.argv[1] if len(sys.argv) > 1 else ""


def ask(id, kind, payload):
    print(json.dumps({"id": id, kind: payload}), flush=True)
    return json.loads(sys.stdin.readline())


def answer(id, op, given):
    def call(module, op, **input):
        reply = ask(id, "invoke", {"prompt": f"prompts/{module}.prompt.md", "op": op, "input": input})
        if "error" in reply:
            raise LookupError(reply["error"]["code"])
        return reply["invoke_result"]

    if op == "quote":
        total = sum(line["price"] * line["qty"] for line in given["lines"])
        if mode == "tax":
            return total * (1 + call("tax", "rate"))
        if mode == "coupon":
            return total - call("coupon", "redeem")
        return round(total * 0.9, 2)
    if op == "take":
        if given["sku"] == "coffee":
            raise LookupError("OUT_OF_STOCK")
        return None
    for line in given["cart"]["lines"]:
        call("inventory" if mode != "stockroom" else "stockroom", "reserve" if mode != "stockroom" else "take", sku=line["sku"], qty=line["qty"])
    return {"total": call("pricing", "quote", lines=given["cart"]["lines"])}


for line in sys.stdin:
    frame = json.loads(line)
    try:
        reply = {"result": answer(frame["id"], frame["call"]["op"], frame["call"]["input"])}
    except LookupError as error:
        reply = {"error": {"code": str(error)}}
    print(json.dumps({"id": frame["id"], **reply}), flush=True)
