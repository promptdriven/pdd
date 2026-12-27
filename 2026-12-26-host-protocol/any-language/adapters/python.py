"""Runs existing Python behind pdd.door.v2. It knows nothing about the shop.
Usage: python3 python.py PROJECT. Everything else comes from the setup frame."""
import asyncio
import importlib
import inspect
import json
import re
import sys
import traceback
import types

wire, sys.stdout = sys.stdout, sys.stderr  # printing must not break the messages
sys.path.insert(0, sys.argv[1])
current = None


def send(frame):
    wire.write(json.dumps(frame) + "\n")
    wire.flush()


def receive():
    line = sys.stdin.readline()
    return json.loads(line) if line else None


modules = receive()["setup"]["modules"]


def module_name(file):
    return file.removesuffix(".py").replace("/", ".")


def type_of(name):
    """The setup names each expected error's class, as `shop/errors.py#OutOfStock`. It is used in both directions."""
    file, kind = name.split("#")
    return getattr(importlib.import_module(module_name(file)), kind)


def ask(kind, payload):
    """What the swapped modules call. It waits for the answer, so ordinary callers need no change."""
    send({"id": current, kind: payload})
    while "call" in (answer := receive()):
        serve(answer)  # a call that arrives while this program waits for a prompt
    if error := answer.get("error"):
        name = modules.get(payload.get("prompt"), {}).get("errors", {}).get(error["code"])
        raise (type_of(name) if name else RuntimeError)(error.get("message", error["code"]))
    return answer["invoke_result" if kind == "invoke" else "reply"]


def stand_in(prompt, op, names, swap):
    signature = inspect.Signature([inspect.Parameter(n, inspect.Parameter.POSITIONAL_OR_KEYWORD) for n in names])

    def database(sql, params=()):
        got = ask("port", {"op": "sql.local_query", "args": {"resource": swap["resource"], "sql": sql, "params": list(params)}})
        return [dict(zip(got["columns"], row)) for row in got["rows"]]

    def prompt_call(*args, **kwargs):
        return ask("invoke", {"prompt": prompt, "op": op, "input": dict(signature.bind(*args, **kwargs).arguments)})

    return database if swap["kind"] == "database" else prompt_call


for prompt, target in modules.items():
    if swap := target.get("swap"):
        name = module_name(target["file"])
        module = types.ModuleType(name)
        vars(module).update({op: stand_in(prompt, op, names, swap) for op, names in target["operations"].items()})
        sys.modules[name] = module
        package, _, leaf = name.rpartition(".")
        setattr(importlib.import_module(package), leaf, module)


def serve(frame):
    global current
    before, current, call = current, frame["id"], frame["call"]
    target = modules[call["prompt"]]
    try:
        function = getattr(importlib.import_module(module_name(target["file"])), call["op"])
        result = function(**{n: call["input"][n] for n in target["operations"][call["op"]] if n in call["input"]})
        reply = {"result": asyncio.run(result) if inspect.iscoroutine(result) else result}
    except Exception as error:
        code = next((code for code, name in target.get("errors", {}).items() if isinstance(error, type_of(name))), None)
        code = code or (str(error) if re.fullmatch("[A-Z][A-Z0-9_]*", str(error)) else None)
        reply = {"error": {"code": code or "code-error", **({"message": str(error)} if code and str(error) != code else {})}}
        if not code:
            traceback.print_exc()
    send({"id": frame["id"], **reply})
    current = before


send({"v": "pdd.door.v2", "setup_ok": True})
while frame := receive():
    serve(frame)
