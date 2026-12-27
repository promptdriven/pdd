"""Writes the setup for each language, in the host's own format. Only file names and the error's type differ."""
import json

files = {"javascript": "src/{}.js", "python": "shop/{}.py", "rust": "src/{}.rs"}
# What the existing code raises when stock runs out. Its callers catch exactly this.
out_of_stock = {"javascript": "src/errors.js#OutOfStock", "python": "shop/errors.py#OutOfStock", "rust": "src/errors.rs#StockError::OutOfStock"}
functions = {
    "checkout": {"checkout": ["cart"]}, "pricing": {"quote": ["lines"]}, "inventory": {"reserve": ["sku", "qty"]},
    "tax": {"rate": []}, "coupon": {"redeem": []}, "stockroom": {"take": ["sku", "qty"]},
    "basket": {"fill": ["lines"], "discounted": ["lines"]}, "db": {"query": ["sql", "params"]},
}


def setup(language, prompts, typed=True):
    modules = {}
    for module, operations in functions.items():
        entry = modules[f"prompts/{module}.prompt.md"] = {"file": files[language].format(module), "operations": operations}
        if module == "db":
            entry["swap"] = {"kind": "database", "resource": "shop"}
        elif module in prompts:
            entry["swap"] = {"kind": "prompt", "prompt": f"prompts/{module}.prompt.md"}
        if module == "stockroom" and typed:
            entry["errors"] = {"OUT_OF_STOCK": out_of_stock[language]}
    return {"modules": modules}


print(json.dumps({language: {
    "code": setup(language, []),
    "mixed": setup(language, ["pricing", "stockroom"]),
    "untyped": setup(language, ["pricing", "stockroom"], typed=False),
} for language in files}))
