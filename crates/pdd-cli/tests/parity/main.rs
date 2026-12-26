#[path = "../../../test-support/cloud_stub.rs"]
mod cloud_stub;
mod mock_lint;
#[path = "../../../test-support/executable.rs"]
mod test_executable;

#[cfg(unix)]
mod agy_session_live_cli;
#[cfg(unix)]
mod auto_switch_4092;
mod cli_version_pin_e2e;
mod client_jit_cli;
#[cfg(unix)]
#[path = "accounts/codex_shared_lease.rs"]
mod codex_shared_lease;
mod draw_cli;
mod formal_and_full_parity;
mod install_herdr_cli;
mod lint_local_base_status_warnings_3959;
mod parity_0157_cli;
mod rust_parity_gaps;
