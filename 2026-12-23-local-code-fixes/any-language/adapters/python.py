"""Runs existing Python behind pdd.door.v2. It knows nothing about the shop.
Usage: python3 python.py plan.json"""
import asyncio
import hashlib
import importlib
import inspect
import json
import sys
import traceback
import types

plan = json.load(open(sys.argv[1]))
wire, sys.stdout = sys.stdout, sys.stderr  # printing must not break the messages
sys.path.insert(0, plan["root"])
current = None


def name_of(file):
    return file.removesuffix(".py").replace("/", ".")


def send(frame):
    wire.write(json.dumps(frame) + "\n")
    wire.flush()


def receive():
    line = sys.stdin.readline()
    return json.loads(line) if line else None


def ask(kind, payload):
    """What the stand-in modules call. It waits for the answer, so ordinary callers need no change."""
    send({"id": current, kind: payload})
    answer = receive()
    if "error" in answer:
        raise RuntimeError(answer["error"]["code"])
    return answer["invoke_result" if kind == "invoke" else "reply"]


def sql(text, params=()):
    statement = "sql-" + hashlib.sha256(text.encode()).hexdigest()[:16]
    return ask("port", {"op": "sql.execute", "args": {"statement": statement, "params": list(params)}})


def stand_in(file, functions):
    name = name_of(file)
    module = types.ModuleType(name)
    vars(module).update(functions)
    sys.modules[name] = module
    package, _, leaf = name.rpartition(".")
    if package:
        setattr(importlib.import_module(package), leaf, module)


def prompt_call(prompt, op, names):
    signature = inspect.Signature([inspect.Parameter(n, inspect.Parameter.POSITIONAL_OR_KEYWORD) for n in names])
    return lambda *args, **kwargs: ask("invoke", {
        "prompt": prompt, "op": op, "input": dict(signature.bind(*args, **kwargs).arguments)})


stand_in(plan["database"]["file"], {plan["database"]["function"]: sql})
for prompt in plan["prompts"]:
    target = plan["modules"][prompt]
    stand_in(target["file"], {op: prompt_call(prompt, op, names) for op, names in target["operations"].items()})

while frame := receive():
    current, call = frame["id"], frame["call"]
    try:
        target = plan["modules"][call["prompt"]]
        function = getattr(importlib.import_module(name_of(target["file"])), call["op"])
        result = function(**{n: call["input"][n] for n in target["operations"][call["op"]] if n in call["input"]})
        reply = {"result": asyncio.run(result) if inspect.iscoroutine(result) else result}
    except Exception as error:
        known = str(error) in plan["errors"]
        reply = {"error": {"code": str(error) if known else "code-error"}}
        if not known:
            traceback.print_exc()
    send({"id": current, **reply})
