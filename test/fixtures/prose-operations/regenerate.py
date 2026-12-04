"""Run the hosted parser from a separate prompt-runtime source checkout."""
import importlib.util
import json
import sys
from pathlib import Path

source = Path(sys.argv[1]) / "prompt_runtime" / "prose_calls.py"
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("hosted_prose_calls", source)
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)

fixtures = Path(__file__).resolve().parent
expected = {
    path.name: sorted(parser.extract_prose_operations(path.read_bytes().decode("utf-8")))
    for path in sorted(fixtures.glob("*.md"))
    if path.name != "README.md"
}
(fixtures / "expected.json").write_text(json.dumps(expected, indent=2) + "\n")
