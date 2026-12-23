"""Stands in for hosted prompts. Pricing gives 10% off. Checkout calls whatever reserves stock and prices the cart."""
import json
import sys


def ask(id, kind, payload):
    print(json.dumps({"id": id, kind: payload}), flush=True)
    return json.loads(sys.stdin.readline())


for line in sys.stdin:
    frame = json.loads(line)
    id, call = frame["id"], frame["call"]
    op, given = call["op"], call["input"]
    if op == "quote" and "tax" in sys.argv:
        reply = ask(id, "invoke", {"prompt": "prompts/tax.prompt.md", "op": "rate", "input": {}})
        answer = {"result": sum(l["price"] * l["qty"] for l in given["lines"]) * (1 + reply["invoke_result"])}
    elif op == "quote":
        answer = {"result": round(sum(l["price"] * l["qty"] for l in given["lines"]) * 0.9, 2)}
    elif op == "stock":
        answer = {"result": ask(id, "port", {"op": "sql.execute", "args": {"statement": "stock", "params": []}})["reply"][0]["stock"]}
    else:
        answer = None
        for l in given["cart"]["lines"]:
            reply = ask(id, "invoke", {"prompt": "prompts/inventory.prompt.md", "op": "reserve", "input": {"sku": l["sku"], "qty": l["qty"]}})
            if "error" in reply:
                answer = {"error": reply["error"]}
                break
        if answer is None:
            reply = ask(id, "invoke", {"prompt": "prompts/pricing.prompt.md", "op": "quote", "input": {"lines": given["cart"]["lines"]}})
            answer = {"result": {"total": reply["invoke_result"]}}
    print(json.dumps({"id": id, **answer}), flush=True)
