use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use serde_json::{json, Value};

use pdd_core::cli::parse_cli;
use pdd_core::core::diff_symbols::extract_diff_summary;
use pdd_core::core::files::{
    inspect_project_files, run_project_files, FilesPorts, FoundTestsView, ReadPromptResult,
    TestPreflightPortResult,
};
use pdd_core::core::lint::diff_spotlight::DiffSpotlightResult;
use pdd_core::core::lint::{run_local_lint, LintPorts, RunLocalLintInput};
use pdd_core::core::owner::{resolve_owners, run_owner, HeadInput, OwnerPorts, PromptInput};
use pdd_core::core::prove::{run_prove, CmdExecOutput, MergeBaseInfo, ProvePorts, RunProveInput};
use pdd_core::core::scenario_preflight::PreflightRefusal;
use pdd_core::core::status::{
    inspect_status, run_status, InstructionStatus, LoadedVerifyConfigPort, StatusFileOwner,
    StatusPorts,
};
use pdd_core::core::svg_lint::lint_svg_document;
use pdd_core::core::update::{analyze_update, AnalyzeUpdateInput, GitChangeEntry, UpdatePorts};

fn load_scenario(name: &str) -> Value {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(name);
    let raw = fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    serde_json::from_str(&raw).unwrap_or_else(|e| panic!("failed to parse {}: {e}", path.display()))
}

fn eval_checks(
    scenario_name: &str,
    step_id: &str,
    checks: &Value,
    result: &Value,
    call_counts: &BTreeMap<String, usize>,
) -> usize {
    let mut total = 0usize;
    let obj = checks.as_object().expect("checks must be object");
    for (criterion, list) in obj {
        let arr = list.as_array().expect("criterion checks must be array");
        for tuple in arr {
            let parts = tuple.as_array().expect("check tuple must be array");
            let target = parts[0].as_str().unwrap();
            let selector = parts[1].as_str().unwrap();
            let op = parts[2].as_str().unwrap();
            let expected = &parts[3];

            let actual: Value = match target {
                "result" => result.pointer(selector).cloned().unwrap_or(Value::Null),
                "calls" => Value::from(*call_counts.get(selector).unwrap_or(&0) as u64),
                other => panic!("{scenario_name}/{step_id} AC {criterion}: unknown target {other}"),
            };

            match op {
                "=" => assert_eq!(
                    &actual, expected,
                    "{scenario_name}/{step_id} AC {criterion}: {target} {selector} expected {expected}, got {actual}\nfull result: {result}"
                ),
                "contains" => {
                    let hay = actual.as_str().unwrap_or_else(|| {
                        panic!(
                            "{scenario_name}/{step_id} AC {criterion}: expected string at {selector}, got {actual}"
                        )
                    });
                    let needle = expected.as_str().unwrap();
                    assert!(
                        hay.contains(needle),
                        "{scenario_name}/{step_id} AC {criterion}: {selector} = {hay:?} did not contain {needle:?}"
                    );
                }
                "count" => {
                    let n = actual
                        .as_array()
                        .unwrap_or_else(|| {
                            panic!(
                                "{scenario_name}/{step_id} AC {criterion}: expected array at {selector}, got {actual}"
                            )
                        })
                        .len();
                    let exp_n = expected.as_u64().unwrap() as usize;
                    assert_eq!(
                        n, exp_n,
                        "{scenario_name}/{step_id} AC {criterion}: {selector} count expected {exp_n}, got {n} ({actual})"
                    );
                }
                "len>=" => {
                    let n = actual
                        .as_array()
                        .unwrap_or_else(|| {
                            panic!(
                                "{scenario_name}/{step_id} AC {criterion}: expected array at {selector}, got {actual}"
                            )
                        })
                        .len();
                    let exp_n = expected.as_u64().unwrap() as usize;
                    assert!(
                        n >= exp_n,
                        "{scenario_name}/{step_id} AC {criterion}: {selector} len expected >= {exp_n}, got {n} ({actual})"
                    );
                }
                other => panic!("{scenario_name}/{step_id}: unsupported check operator {other}"),
            }
            total += 1;
        }
    }
    total
}

fn world_get(world: &Value, pointer: &str, key: &str) -> Option<Value> {
    world
        .pointer(pointer)
        .and_then(Value::as_object)
        .and_then(|m| m.get(key))
        .cloned()
}

// 1. core-cli.json (9 steps, 37 checks)
#[test]
fn replay_core_cli_vectors() {
    let scenario = load_scenario("core-cli.json");
    let steps = scenario["steps"].as_array().unwrap();
    let mut checks_run = 0usize;
    for step in steps {
        let step_id = step["id"].as_str().unwrap();
        let op = step["op"].as_str().unwrap();
        assert_eq!(op, "parseCli");
        let argv: Vec<String> = step["input"]["argv"]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_str().unwrap().to_string())
            .collect();
        let res = parse_cli(&argv);
        let res_val = serde_json::to_value(&res).unwrap();
        checks_run += eval_checks(
            "core-cli.json",
            step_id,
            &step["checks"],
            &res_val,
            &BTreeMap::new(),
        );
    }
    assert_eq!(steps.len(), 9);
    assert_eq!(checks_run, 37);
}

// 2. core-status.json (5 steps, 26 checks)
struct VectorStatusPorts {
    world: Value,
    calls: BTreeMap<String, usize>,
}

impl VectorStatusPorts {
    fn bump(&mut self, name: &str) {
        *self.calls.entry(name.to_string()).or_insert(0) += 1;
    }
}

impl StatusPorts for VectorStatusPorts {
    fn resolve_root(&mut self, cwd: &str) -> Option<String> {
        self.bump("repo.resolveRoot");
        world_get(&self.world, "/roots", cwd).and_then(|v| v.as_str().map(str::to_string))
    }
    fn find_tests(&mut self, root: &str) -> Option<FoundTestsView> {
        self.bump("preflight.findTests");
        world_get(&self.world, "/preflight", root).and_then(|v| serde_json::from_value(v).ok())
    }
    fn changed_files(&mut self, root: &str) -> Vec<String> {
        self.bump("git.changedFiles");
        world_get(&self.world, "/changed_files", root)
            .and_then(|v| serde_json::from_value(v).ok())
            .unwrap_or_default()
    }
    fn read_instruction(&mut self, root: &str) -> Option<InstructionStatus> {
        self.bump("fs.readInstruction");
        world_get(&self.world, "/instructions", root).and_then(|v| serde_json::from_value(v).ok())
    }
    fn load_config(&mut self, root: &str) -> Option<LoadedVerifyConfigPort> {
        self.bump("verify.loadConfig");
        world_get(&self.world, "/verify_configs", root).and_then(|v| serde_json::from_value(v).ok())
    }
    fn find_owners(&mut self, path: &str) -> Option<StatusFileOwner> {
        self.bump("owner.findOwners");
        world_get(&self.world, "/owners", path).and_then(|v| serde_json::from_value(v).ok())
    }
}

#[test]
fn replay_core_status_vectors() {
    let scenario = load_scenario("core-status.json");
    let world = scenario["initial_world"].clone();
    let steps = scenario["steps"].as_array().unwrap();
    let mut checks_run = 0usize;

    for step in steps {
        let step_id = step["id"].as_str().unwrap();
        let op = step["op"].as_str().unwrap();
        let inp = &step["input"];
        let cwd = inp["cwd"].as_str().unwrap();
        let paths: Vec<String> = inp["paths"]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_str().unwrap().to_string())
            .collect();
        let changed = inp["changed"].as_bool().unwrap();

        let mut ports = VectorStatusPorts {
            world: world.clone(),
            calls: BTreeMap::new(),
        };

        let res_val = match op {
            "inspectStatus" => {
                let v = inspect_status(cwd, &paths, changed, &mut ports).unwrap();
                // Extra invariant from TEST-VECTORS.md: verify.paths[0] omits "run"
                let val = serde_json::to_value(&v).unwrap();
                for p in val["verify"]["paths"].as_array().unwrap() {
                    assert!(p.get("run").is_none(), "verify.paths must omit run");
                }
                val
            }
            "runStatus" => {
                let json_flag = inp["json"].as_bool().unwrap();
                let r = run_status(cwd, &paths, changed, json_flag, &mut ports);
                if step_id == "status-human-summary" {
                    assert!(r.stdout.lines().count() <= 12);
                }
                serde_json::to_value(&r).unwrap()
            }
            other => panic!("unexpected op {other}"),
        };

        checks_run += eval_checks(
            "core-status.json",
            step_id,
            &step["checks"],
            &res_val,
            &ports.calls,
        );
    }
    assert_eq!(steps.len(), 5);
    assert_eq!(checks_run, 25);
}

// 3. core-owner.json (6 steps, 21 checks)
struct VectorOwnerPorts {
    world: Value,
    calls: BTreeMap<String, usize>,
}

impl VectorOwnerPorts {
    fn bump(&mut self, name: &str) {
        *self.calls.entry(name.to_string()).or_insert(0) += 1;
    }
}

impl OwnerPorts for VectorOwnerPorts {
    fn git_files(&mut self, root: &str) -> Option<Vec<String>> {
        self.bump("git.files");
        world_get(&self.world, "/repo_files", root).and_then(|v| serde_json::from_value(v).ok())
    }
    fn read_head(&mut self, path: &str) -> Option<String> {
        self.bump("fs.readHead");
        world_get(&self.world, "/heads", path).and_then(|v| v.as_str().map(str::to_string))
    }
}

#[test]
fn replay_core_owner_vectors() {
    let scenario = load_scenario("core-owner.json");
    let world = scenario["initial_world"].clone();
    let steps = scenario["steps"].as_array().unwrap();
    let mut checks_run = 0usize;

    for step in steps {
        let step_id = step["id"].as_str().unwrap();
        let op = step["op"].as_str().unwrap();
        let inp = &step["input"];

        let mut ports = VectorOwnerPorts {
            world: world.clone(),
            calls: BTreeMap::new(),
        };

        let res_val = match op {
            "resolveOwners" => {
                let paths: Vec<String> = serde_json::from_value(inp["paths"].clone()).unwrap();
                let all_paths: Vec<String> =
                    serde_json::from_value(inp["allPaths"].clone()).unwrap();
                let bindings = inp["bindings"].as_str();
                let heads: Vec<HeadInput> = serde_json::from_value(inp["heads"].clone()).unwrap();
                let prompts: Vec<PromptInput> =
                    serde_json::from_value(inp["prompts"].clone()).unwrap();
                let res = resolve_owners(&paths, &all_paths, bindings, false, &heads, &prompts);
                serde_json::to_value(&res).unwrap()
            }
            "runOwner" => {
                let cwd = inp["cwd"].as_str().unwrap();
                let paths: Vec<String> = serde_json::from_value(inp["paths"].clone()).unwrap();
                let json_flag = inp["json"].as_bool().unwrap();
                let res = run_owner(cwd, &paths, json_flag, &mut ports);
                serde_json::to_value(&res).unwrap()
            }
            other => panic!("unexpected op {other}"),
        };

        checks_run += eval_checks(
            "core-owner.json",
            step_id,
            &step["checks"],
            &res_val,
            &ports.calls,
        );
    }
    assert_eq!(steps.len(), 6);
    assert_eq!(checks_run, 21);
}

// 4. core-files.json (4 steps, 17 checks)
struct VectorFilesPorts {
    world: Value,
    calls: BTreeMap<String, usize>,
}

impl VectorFilesPorts {
    fn bump(&mut self, name: &str) {
        *self.calls.entry(name.to_string()).or_insert(0) += 1;
    }
}

impl FilesPorts for VectorFilesPorts {
    fn resolve_root(&mut self, cwd: &str) -> Option<String> {
        self.bump("repo.resolveRoot");
        world_get(&self.world, "/roots", cwd).and_then(|v| v.as_str().map(str::to_string))
    }
    fn find_tests(&mut self, root: &str) -> Result<Option<FoundTestsView>, String> {
        self.bump("preflight.findTests");
        Ok(world_get(&self.world, "/found", root).and_then(|v| serde_json::from_value(v).ok()))
    }
    fn read_prompt(&mut self, path: &str) -> Option<ReadPromptResult> {
        self.bump("preflight.readPrompt");
        world_get(&self.world, "/prompts", path).and_then(|v| serde_json::from_value(v).ok())
    }
    fn prompt_markdown_targets(&mut self, path: &str) -> Vec<String> {
        self.bump("preflight.promptMarkdownTargets");
        world_get(&self.world, "/markdown_targets", path)
            .and_then(|v| serde_json::from_value(v).ok())
            .unwrap_or_default()
    }
    fn prompt_refusal(&mut self, path: &str) -> Option<PreflightRefusal> {
        self.bump("preflight.promptRefusal");
        world_get(&self.world, "/prompt_refusals", path)
            .and_then(|v| serde_json::from_value(v).ok())
    }
    fn prompt_schema_refusals(&mut self, path: &str) -> Vec<PreflightRefusal> {
        self.bump("preflight.promptSchemaRefusals");
        world_get(&self.world, "/schema_refusals", path)
            .and_then(|v| serde_json::from_value(v).ok())
            .unwrap_or_default()
    }
    fn preflight(&mut self, path: &str) -> Option<TestPreflightPortResult> {
        self.bump("preflight.preflight");
        world_get(&self.world, "/test_preflight", path).and_then(|v| serde_json::from_value(v).ok())
    }
}

#[test]
fn replay_core_files_vectors() {
    let scenario = load_scenario("core-files.json");
    let world = scenario["initial_world"].clone();
    let steps = scenario["steps"].as_array().unwrap();
    let mut checks_run = 0usize;

    for step in steps {
        let step_id = step["id"].as_str().unwrap();
        let op = step["op"].as_str().unwrap();
        let inp = &step["input"];
        let mut ports = VectorFilesPorts {
            world: world.clone(),
            calls: BTreeMap::new(),
        };

        let res_val = match op {
            "inspectProjectFiles" => {
                let root = inp["root"].as_str().unwrap();
                let res = inspect_project_files(root, &mut ports).unwrap();
                serde_json::to_value(&res).unwrap()
            }
            "runProjectFiles" => {
                let cwd = inp["cwd"].as_str().unwrap();
                let json_flag = inp["json"].as_bool().unwrap();
                let res = run_project_files(cwd, json_flag, &mut ports);
                serde_json::to_value(&res).unwrap()
            }
            other => panic!("unexpected op {other}"),
        };

        checks_run += eval_checks(
            "core-files.json",
            step_id,
            &step["checks"],
            &res_val,
            &ports.calls,
        );
    }
    assert_eq!(steps.len(), 4);
    assert_eq!(checks_run, 17);
}

// 5. core-update.json (5 steps, 23 checks)
struct VectorUpdatePorts {
    world: Value,
    calls: BTreeMap<String, usize>,
}

impl VectorUpdatePorts {
    fn bump(&mut self, name: &str) {
        *self.calls.entry(name.to_string()).or_insert(0) += 1;
    }
}

impl UpdatePorts for VectorUpdatePorts {
    fn git_entries(&mut self, root: &str) -> Vec<GitChangeEntry> {
        self.bump("git.entries");
        world_get(&self.world, "/entries", root)
            .and_then(|v| serde_json::from_value(v).ok())
            .unwrap_or_default()
    }
    fn git_diff(&mut self, path: &str) -> String {
        self.bump("git.diff");
        world_get(&self.world, "/diffs", path)
            .and_then(|v| v.as_str().map(str::to_string))
            .unwrap_or_default()
    }
    fn read_file(&mut self, path: &str) -> Option<String> {
        self.bump("fs.readFile");
        world_get(&self.world, "/files", path).and_then(|v| v.as_str().map(str::to_string))
    }
}

#[test]
fn replay_core_update_vectors() {
    let scenario = load_scenario("core-update.json");
    let world = scenario["initial_world"].clone();
    let steps = scenario["steps"].as_array().unwrap();
    let mut checks_run = 0usize;

    for step in steps {
        let step_id = step["id"].as_str().unwrap();
        let op = step["op"].as_str().unwrap();
        let inp = &step["input"];
        let mut ports = VectorUpdatePorts {
            world: world.clone(),
            calls: BTreeMap::new(),
        };

        let res_val = match op {
            "extractDiffSummary" => {
                let diff = inp["diffText"].as_str().unwrap();
                let res = extract_diff_summary(diff);
                serde_json::to_value(&res).unwrap()
            }
            "analyzeUpdate" => {
                let req = AnalyzeUpdateInput {
                    cwd: inp["cwd"].as_str().unwrap().to_string(),
                    files: serde_json::from_value(inp["files"].clone()).unwrap(),
                    from: inp.get("from").and_then(Value::as_str).map(str::to_string),
                    all: inp["all"].as_bool().unwrap(),
                    branch: inp["branch"].as_bool().unwrap(),
                    check: inp["check"].as_bool().unwrap(),
                    write: inp["write"].as_bool().unwrap(),
                };
                let res = analyze_update(&req, &mut ports);
                serde_json::to_value(&res).unwrap()
            }
            other => panic!("unexpected op {other}"),
        };

        checks_run += eval_checks(
            "core-update.json",
            step_id,
            &step["checks"],
            &res_val,
            &ports.calls,
        );
    }
    assert_eq!(steps.len(), 5);
    assert_eq!(checks_run, 23);
}

// 6. core-lint.json (6 steps, 28 checks)
struct VectorLintPorts {
    world: Value,
    calls: BTreeMap<String, usize>,
}

impl VectorLintPorts {
    fn bump(&mut self, name: &str) {
        *self.calls.entry(name.to_string()).or_insert(0) += 1;
    }
}

impl LintPorts for VectorLintPorts {
    fn git_files(&mut self, root: &str) -> Option<Vec<String>> {
        self.bump("git.files");
        world_get(&self.world, "/repo_files", root).and_then(|v| serde_json::from_value(v).ok())
    }
    fn diff_spotlight(
        &mut self,
        root: &str,
        _base_ref: Option<&str>,
    ) -> Option<DiffSpotlightResult> {
        self.bump("git.diffSpotlight");
        world_get(&self.world, "/diff_spotlights", root)
            .and_then(|v| serde_json::from_value(v).ok())
    }
    fn read_file(&mut self, key: &str) -> Option<String> {
        self.bump("fs.readFile");
        world_get(&self.world, "/files", key).and_then(|v| v.as_str().map(str::to_string))
    }
}

#[test]
fn replay_core_lint_vectors() {
    let scenario = load_scenario("core-lint.json");
    let world = scenario["initial_world"].clone();
    let steps = scenario["steps"].as_array().unwrap();
    let mut checks_run = 0usize;

    for step in steps {
        let step_id = step["id"].as_str().unwrap();
        let op = step["op"].as_str().unwrap();
        assert_eq!(op, "runLocalLint");
        let inp = &step["input"];
        let mut ports = VectorLintPorts {
            world: world.clone(),
            calls: BTreeMap::new(),
        };

        let req = RunLocalLintInput {
            cwd: inp["cwd"].as_str().unwrap().to_string(),
            words: serde_json::from_value(inp["words"].clone()).unwrap(),
            diff: inp.get("diff").and_then(Value::as_bool).unwrap_or(false),
            base_ref: inp
                .get("baseRef")
                .and_then(Value::as_str)
                .map(str::to_string),
            local: inp.get("local").and_then(Value::as_bool).unwrap_or(true),
            json: inp["json"].as_bool().unwrap(),
        };
        let res = run_local_lint(&req, &mut ports);
        let res_val = serde_json::to_value(&res).unwrap();

        checks_run += eval_checks(
            "core-lint.json",
            step_id,
            &step["checks"],
            &res_val,
            &ports.calls,
        );
    }
    assert_eq!(steps.len(), 6);
    assert_eq!(checks_run, 28);
}

// 7. core-svg-lint.json (5 steps, 13 checks)
#[test]
fn replay_core_svg_lint_vectors() {
    let scenario = load_scenario("core-svg-lint.json");
    let steps = scenario["steps"].as_array().unwrap();
    let mut checks_run = 0usize;

    for step in steps {
        let step_id = step["id"].as_str().unwrap();
        let op = step["op"].as_str().unwrap();
        assert_eq!(op, "lintSvgDocument");
        let inp = &step["input"];
        let res = lint_svg_document(
            inp["promptPath"].as_str().unwrap(),
            inp["promptText"].as_str().unwrap(),
            inp["drawingPath"].as_str().unwrap(),
            inp["svgXml"].as_str().unwrap(),
            inp["plainLinkOnly"].as_bool().unwrap(),
        );
        let res_val = serde_json::to_value(&res).unwrap();
        checks_run += eval_checks(
            "core-svg-lint.json",
            step_id,
            &step["checks"],
            &res_val,
            &BTreeMap::new(),
        );
    }
    assert_eq!(steps.len(), 5);
    assert_eq!(checks_run, 13);
}

// 8. core-prove.json (7 steps, 20 checks)
struct VectorProvePorts {
    world: Value,
    calls: BTreeMap<String, usize>,
}

impl VectorProvePorts {
    fn bump(&mut self, name: &str) {
        *self.calls.entry(name.to_string()).or_insert(0) += 1;
    }
}

impl ProvePorts for VectorProvePorts {
    fn merge_base(&mut self, root: &str, _base_ref: Option<&str>) -> Option<MergeBaseInfo> {
        self.bump("git.mergeBase");
        world_get(&self.world, "/merge_bases", root).and_then(|v| serde_json::from_value(v).ok())
    }
    fn load_config(
        &mut self,
        root: &str,
        _base_sha: Option<&str>,
    ) -> Option<LoadedVerifyConfigPort> {
        self.bump("verify.loadConfig");
        world_get(&self.world, "/verify_configs", root).and_then(|v| serde_json::from_value(v).ok())
    }
    fn exec_cmd(&mut self, key: &str, _timeout_minutes: i64) -> Option<CmdExecOutput> {
        self.bump("cmd.exec");
        world_get(&self.world, "/commands", key).and_then(|v| serde_json::from_value(v).ok())
    }
    fn host_capability(&mut self, name: &str) -> bool {
        self.bump("host.capabilities");
        world_get(&self.world, "/capabilities", name)
            .and_then(|v| v.as_bool())
            .unwrap_or(false)
    }
}

#[test]
fn replay_core_prove_vectors() {
    let scenario = load_scenario("core-prove.json");
    let world = scenario["initial_world"].clone();
    let steps = scenario["steps"].as_array().unwrap();
    let mut checks_run = 0usize;

    for step in steps {
        let step_id = step["id"].as_str().unwrap();
        let op = step["op"].as_str().unwrap();
        assert_eq!(op, "runProve");
        let inp = &step["input"];
        let mut ports = VectorProvePorts {
            world: world.clone(),
            calls: BTreeMap::new(),
        };

        let req = RunProveInput {
            cwd: inp["cwd"].as_str().unwrap().to_string(),
            base: inp.get("base").and_then(Value::as_str).map(str::to_string),
            test: inp.get("test").and_then(Value::as_str).map(str::to_string),
            expect: inp
                .get("expect")
                .and_then(Value::as_str)
                .map(str::to_string),
            overlay: inp
                .get("overlay")
                .and_then(|v| serde_json::from_value(v.clone()).ok())
                .unwrap_or_default(),
            setup: inp.get("setup").and_then(Value::as_str).map(str::to_string),
            timeout_minutes: inp
                .get("timeoutMinutes")
                .and_then(Value::as_i64)
                .unwrap_or(10),
            json: inp["json"].as_bool().unwrap(),
        };

        let res = run_prove(&req, &mut ports);
        let res_val = json!({
            "exitCode": res.exit_code,
            "outcome": res.outcome,
            "receipt": res.receipt.as_ref().map(|r| r.to_json_value()),
        });

        checks_run += eval_checks(
            "core-prove.json",
            step_id,
            &step["checks"],
            &res_val,
            &ports.calls,
        );
    }
    assert_eq!(steps.len(), 7);
    assert_eq!(checks_run, 20);
}
