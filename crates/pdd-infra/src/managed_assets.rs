// Prompt: prompts/cli/runtime-seam.prompt.md

pub const RUNNER_DOOR_V2_JS: &str = "door-v2-js.mjs";
pub const RUNNER_DOOR_V2_PY: &str = "door-v2-py.py";
pub const RUNNER_BRIDGE: &str = "bridge.mjs";
pub const RUNNER_CACHE: &str = "cache.mjs";
pub const RUNNER_MODULE_HOST: &str = "module-host.mjs";
pub const RUNNER_OPERATIONS: &str = "operations.mjs";
pub const RUNNER_RUNTIME_RUNNER: &str = "runtime-runner.mjs";
pub const RUNNER_SIM_AST_VM: &str = "sim-ast-vm.py";
pub const RUNNER_TRY_DOORS: &str = "try-doors.mjs";

pub const COMPLETE_MARKER: &str = ".complete";

pub struct EmbeddedRunner {
    pub name: &'static str,
    pub contents: &'static str,
    pub executable: bool,
}

pub const EMBEDDED_RUNNERS: &[EmbeddedRunner] = &[
    EmbeddedRunner {
        name: RUNNER_DOOR_V2_JS,
        contents: include_str!("../../../runtime-jit/door-v2-js.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: RUNNER_DOOR_V2_PY,
        contents: include_str!("../../../runtime-jit/door-v2-py.py"),
        executable: false,
    },
    EmbeddedRunner {
        name: RUNNER_BRIDGE,
        contents: include_str!("../../../runtime-jit/bridge.mjs"),
        executable: true,
    },
    EmbeddedRunner {
        name: RUNNER_CACHE,
        contents: include_str!("../../../runtime-jit/cache.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: RUNNER_MODULE_HOST,
        contents: include_str!("../../../runtime-jit/module-host.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: RUNNER_OPERATIONS,
        contents: include_str!("../../../runtime-jit/operations.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: RUNNER_RUNTIME_RUNNER,
        contents: include_str!("../../../runtime-jit/runtime-runner.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: RUNNER_SIM_AST_VM,
        contents: include_str!("../../../runtime-jit/sim-ast-vm.py"),
        executable: true,
    },
    EmbeddedRunner {
        name: RUNNER_TRY_DOORS,
        contents: include_str!("../../../runtime-jit/try-doors.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: "hosted-context.mjs",
        contents: include_str!("../../../runtime-jit/hosted-context.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: "headless-call.mjs",
        contents: include_str!("../../../runtime-jit/headless-call.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: "execute-real.mjs",
        contents: include_str!("../../../runtime-jit/execute-real.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: "plain-ui-serve.mjs",
        contents: include_str!("../../../runtime-jit/plain-ui-serve.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: "managed-serve.mjs",
        contents: include_str!("../../../runtime-jit/managed-serve.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: "runtime-scope.mjs",
        contents: include_str!("../../../runtime-jit/runtime-scope.mjs"),
        executable: false,
    },
    EmbeddedRunner {
        name: "child-env-pattern.txt",
        contents: include_str!("../../../runtime-jit/child-env-pattern.txt"),
        executable: false,
    },
];
