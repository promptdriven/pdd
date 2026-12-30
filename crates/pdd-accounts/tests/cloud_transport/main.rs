mod cloud_gzip;
mod cloud_retry;
mod cloud_transport_cause_4388;
#[path = "../../../test-support/executable.rs"]
mod test_executable;
mod wave2_core_claude_accounts;

/// Pre-initializes the process-global `shared_cloud_client()` `OnceLock` (native TLS root store +
/// Tokio runtime) before timed request tests start their deadline clocks so 16-thread cold-start
/// contention cannot burn per-request test timeouts.
pub(crate) fn warm_shared_cloud_client() {
    let _ = pdd_infra::http::shared_cloud_client();
}
