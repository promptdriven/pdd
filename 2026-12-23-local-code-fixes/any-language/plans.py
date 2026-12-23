"""Writes what the planner would hand over: files, functions, parameters and which modules are prompts now."""
import json
import pathlib
import sys

here, work = pathlib.Path(__file__).resolve().parent, pathlib.Path(sys.argv[1]).resolve()
files = {"javascript": "src/{}.js", "python": "shop/{}.py", "rust": "src/{}.rs"}
functions = {"checkout": {"checkout": ["cart"]}, "pricing": {"quote": ["lines"]},
             "inventory": {"reserve": ["sku", "qty"]}, "tax": {"rate": []}}
trial = {"hosted": ["python3", str(here / "hosted_stand_in.py")],
         "hosted_tax": ["python3", str(here / "hosted_stand_in.py"), "tax"]}
for language, file in files.items():
    trial[language] = {}
    for name, prompts in {"code": [], "mixed": ["prompts/pricing.prompt.md"]}.items():
        plan = work / f"{language}-{name}.json"
        plan.write_text(json.dumps({
            "root": str(here / "shops" / language), "package": "shop",
            "modules": {f"prompts/{m}.prompt.md": {"file": file.format(m), "operations": f} for m, f in functions.items()},
            "database": {"file": file.format("db"), "function": "query"}, "prompts": prompts, "errors": ["OUT_OF_STOCK"]}))
        trial[language][name] = {
            "javascript": ["node", str(here / "adapters/javascript.mjs"), str(plan)],
            "python": ["python3", str(here / "adapters/python.py"), str(plan)],
            "rust": [str(work / f"rust-{name}/target/debug/pdd_door")]}[language]
(work / "trial.json").write_text(json.dumps(trial))
