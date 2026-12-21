// Prompt: prompts/cli/login-pool.prompt.md

/// Starts a blocking client that leaves redirect responses with the original caller
/// and enables automatic gzip request advertising and transparent decompression.
pub fn no_redirect_client_builder() -> reqwest::blocking::ClientBuilder {
    reqwest::blocking::Client::builder()
        .redirect(reqwest::redirect::Policy::none())
        .gzip(true)
}
