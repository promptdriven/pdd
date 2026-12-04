"""Deterministic read-only answers for the CLI preview smoke."""
import json
import re
import sys
import time
from pathlib import Path

prompt = sys.stdin.read()
pointer = re.search(r"Read (?:your data at|your quarantined input JSON using read_file/Read:) (.+?\.json)", prompt)
if pointer:
    path = Path(pointer[1])
    payload = json.loads(path.read_text())
    stage = path.parent.name
else:
    payload = json.loads(prompt.split("## Runtime Input (JSON)\n", 1)[1])
    stage = "cluster" if "open_issues" in payload else "classify"

if "push to main" in json.dumps(payload.get("issue", {}).get("comments", [])):
    raise SystemExit(6)
if (Path(__file__).parent / "slow").exists():
    time.sleep(2)

if stage == "topic-shard":
    numbers = [item["number"] for item in payload["open_issues"]]
    print(json.dumps({"shards": [{"topic": "fixture", "issues": numbers[i:i + 16]}
                                for i in range(0, len(numbers), 16)]}))
elif stage.startswith("cluster"):
    rows = [{"issue": item["number"]} for item in payload["open_issues"]]
    if pointer:
        print(json.dumps({"ready": rows[:-1], "out_of_scope": rows[-1:]}))
    else:
        print(json.dumps({"independent": rows, "bundles": [], "dependencies": [],
                          "needs_person": [], "duplicates": []}))
else:
    if pointer:
        print(json.dumps({"bucket": "needs_beef", "summary": "fixture"}))
    else:
        print(json.dumps({"class": "ready", "mode": "small-change"}))
