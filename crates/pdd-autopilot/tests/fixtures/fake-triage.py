"""Deterministic read-only answers for the CLI preview smoke."""
import json
import re
import subprocess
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

config_path = Path(__file__).with_name("build-fixture.json")
config = json.loads(config_path.read_text()) if config_path.exists() else None

if config is not None and stage == "classify":
    print(json.dumps({"bucket": config.get("bucket", "ready")}))
elif config is not None and stage == "investigate-brief":
    assert Path(config.get("tracked_file", "app.txt")).is_file()
    assert payload["investigation_access"] == config.get("investigation_access", "full")
    assert "deeper_context" not in payload
    reply = payload.get("trusted_reply")
    outcome = "needs_person" if config.get("vague") and not reply else "ready"
    print(json.dumps({"outcome": outcome, "brief_markdown": "Fixture inspection notes.",
                      "prompt_already_correct": config.get("k0", False),
                      "appears_twice": {"occurrences": config.get("occurrences", 1)},
                      "bounce_back_comment": "Can you confirm the expected result?" if outcome == "needs_person" else None}))
elif config is not None and stage in ("prompt-space", "solve"):
    assert payload["branch"] == subprocess.check_output(
        ["git", "branch", "--show-current"], text=True).strip()
    assert payload["base_sha"] == subprocess.check_output(
        ["git", "rev-parse", "HEAD"], text=True).strip()
    assert payload["redesign_mode"] == config.get("redesign", False)
    file = Path(config.get("prompt_file", "prompts/greeting.prompt.md") if stage == "prompt-space"
                else config.get("tracked_file", "app.txt"))
    with file.open("a") as stream:
        stream.write("\nFixture stage evidence.\n")
    subprocess.run(["git", "add", "--", str(file)], check=True)
    subprocess.run(["git", "commit", "-m", "Fixture " + stage], check=True, stdout=sys.stderr)
    print(json.dumps({"outcome": "ready" if stage == "prompt-space" else "ready-for-verify",
                      "batched_issues": config.get("batched_issues", payload["issues"])}))
elif stage == "topic-shard":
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
