//! Regression tests ensuring plain English `bearer`/`basic` prose is preserved
//! while real credentials and `Authorization` headers remain strictly redacted.

use pdd_infra::redact::redact_secrets;

#[test]
fn preserves_plain_english_bearer_and_basic_prose() {
    let cases = [
        "Cloud Accounts GET /v1/accounts failed (401): Invalid or expired bearer token.",
        "Bearer token",
        "basic auth",
        "Use basic credentials or bearer headers.",
        "The bearer scheme and basic authentication mode are supported.",
        "Check bearer tokens, basic authorization, bearer prefix, bearer format, basic access, and bearer flow.",
    ];
    for input in cases {
        let actual = redact_secrets(input, &[]);
        assert_eq!(actual, input, "plain prose should not be redacted: {input}");
        assert!(
            !actual.contains("[redacted]"),
            "unexpected [redacted] in prose: {actual}"
        );
    }
}

#[test]
fn still_redacts_real_bearer_basic_tokens_and_authorization_headers() {
    let auth_header_cases = [
        "Authorization: Bearer token",
        "Authorization: Basic auth",
        "Authorization: Bearer gho_abc123456",
        "authorization: Basic dXNlcjpwYXNz",
    ];
    for input in auth_header_cases {
        let actual = redact_secrets(input, &[]);
        assert!(
            actual.contains("[redacted]"),
            "Authorization header must be redacted: {input} -> {actual}"
        );
        assert!(
            !actual.contains("gho_abc123456") && !actual.contains("dXNlcjpwYXNz"),
            "credential leaked in Authorization header: {actual}"
        );
        assert!(
            !actual.contains("Bearer token") && !actual.contains("Basic auth"),
            "Authorization header value must be fully redacted: {actual}"
        );
    }

    let credential_cases = [
        ("Bearer gho_abc123456", "gho_abc123456"),
        (
            "Bearer eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxMjM0NTY3ODkwIn0.signature123",
            "eyJhbGciOiJIUzI1NiJ9",
        ),
        ("Bearer eyJhbGciOi...", "eyJhbGciOi"),
        ("Bearer secret-token-123", "secret-token-123"),
        ("Bearer secret123", "secret123"),
        ("Bearer abc123", "abc123"),
        ("Bearer tok_xyz", "tok_xyz"),
        ("Bearer my-secret-token", "my-secret-token"),
        ("Basic dXNlcjpwYXNz", "dXNlcjpwYXNz"),
    ];
    for (input, secret) in credential_cases {
        let actual = redact_secrets(input, &[]);
        assert_eq!(
            actual, "[redacted]",
            "credential phrase must redact cleanly: {input} -> {actual}"
        );
        assert!(
            !actual.contains(secret),
            "secret value leaked: {input} -> {actual}"
        );
    }

    let kv_after_prose = redact_secrets("Bearer token: secret123", &[]);
    assert!(
        !kv_after_prose.contains("secret123") && kv_after_prose.contains("[redacted]"),
        "value after `Bearer token:` must still be redacted: {kv_after_prose}"
    );
}
