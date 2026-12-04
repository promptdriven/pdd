# Prompt: prompts/cli/door-starters.prompt.md

"""Import serve and pass your repository's dispatcher and known call names."""
import json
import sys


def saved_reply(simulation, calls, name, args=None):
    """Record a port event and replay a fixture.lookup case."""
    if args is None:
        args = {}
    calls.append(name)
    binding = simulation[name]
    if binding["action"] != "fixture.lookup":
        raise ValueError(f"Unsupported saved-reply action for {name}")
    index = calls.count(name)
    for case in binding["cases"]:
        if case.get("call_index", index) == index and case.get("args", args) == args:
            return case["result"]
    raise LookupError(f"No saved reply for {name} call {index}")


def _send(message):
    print(json.dumps(message, allow_nan=False, separators=(",", ":")), flush=True)


def serve(dispatch, names):
    """Run dispatch(entry_path, operation, input, world, simulation) over stdio."""
    _send({"v": "pdd.door.v1", "hello": {"calls": list(names)}})
    for line in sys.stdin:
        request = json.loads(line)
        reply = dispatch(
            request["entry_path"],
            request["operation"],
            request["input"],
            request["world"],
            request["simulation"],
        )
        _send({**reply, "id": request["id"]})
