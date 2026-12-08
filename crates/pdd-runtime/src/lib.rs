//! Pure-Rust Prompt Runtime client, Short JSON execution overlay, `pdd test`,
//! `pdd test --target code`, `pdd lint --remote`, `pdd lint --codex`, direct prompt/Story run,
//! `--live-local` owner-local command bridge, `--serve` proxy controls, `pdd jobs`, and stdio
//! `pdd mcp` server (zero Node!). The opt-in `pdd jit` and `pdd test --jit` commands alone
//! delegate to the Node.js Client JIT host (`jit`).

pub mod ai_lint;
pub mod check;
pub mod client;
pub mod compiled_test;
pub mod direct;
pub mod jit;
pub mod jobs;
pub mod live_local;
pub mod mcp;

pub use check::{run_check, run_check_ext, run_request_mode, CheckOptions, CheckOptionsExt};
pub use client::{
    check_runtime_health, is_safe_http_browser_url, refused_browser_link_message,
    valid_browser_link, BrowserLinkKind, HealthStatus, RuntimeClient,
};
pub use compiled_test::blind_build::{run_blind_build, BlindBuildOptions};
pub use compiled_test::target_both::{run_target_both, TargetBothOptions};
pub use compiled_test::{run_compiled_test, run_compiled_test_ext, run_compiled_test_with_verbose};
pub use direct::doors::open_serve_door_with_options;
pub use direct::serve_config::ServeOptions;
pub use direct::{run_try, run_try_ext, TryOptions, TryOptionsExt};
pub use jobs::run_jobs;
pub use live_local::LiveLocalOptions;
pub use mcp::{run_mcp, serve_mcp_io};
