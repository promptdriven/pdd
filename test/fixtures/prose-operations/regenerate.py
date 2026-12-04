"""Run the hosted parser from a separate prompt-runtime source checkout."""
import importlib.util
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
runtime = Path(sys.argv[1]) / "prompt_runtime"


def load_runtime_module(name):
    spec = importlib.util.spec_from_file_location(name, runtime / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


parser = load_runtime_module("prose_calls")
context = load_runtime_module("prompt_context_summary")
fixtures = Path(__file__).resolve().parent
expected = {}
for path in sorted(fixtures.glob("*.md")):
    if path.name != "README.md":
        source = path.read_bytes().decode("utf-8")
        interface = context.extract_prompt_interface(source)
        expected[path.name] = sorted(parser._declared_prompt_operations(source, interface))

(fixtures / "expected.json").write_text(json.dumps(expected, indent=2) + "\n")
