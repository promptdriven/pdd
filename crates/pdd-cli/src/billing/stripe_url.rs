// Prompt: prompts/cli/billing.prompt.md

//! Fail-closed Stripe Checkout / Setup URL allowlist validator.

use url::{Host, Url};

const MAX_CHECKOUT_URL_LEN: usize = 2048;
pub const UNTRUSTED_CHECKOUT_URL_ERROR: &str =
    "Refused untrusted checkout URL: expected https://checkout.stripe.com/.";

/// Strictly validates that a checkout or card-setup URL uses `https://`,
/// exact host `checkout.stripe.com`, zero embedded credentials, default/443 port,
/// printable shell-safe ASCII characters only, no leading `//` or `..` traversal,
/// and a non-empty path beyond `/`. Returns the canonical WHATWG URL string.
pub fn validate_stripe_checkout_url(raw: &str) -> Result<String, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty()
        || trimmed.len() > MAX_CHECKOUT_URL_LEN
        || !trimmed.is_ascii()
        || trimmed.bytes().any(|b| {
            b <= 0x20
                || b >= 0x7f
                || matches!(
                    b,
                    b'\\' | b'"' | b'\'' | b'<' | b'>' | b'`' | b'{' | b'}' | b'|' | b'^'
                )
        })
    {
        return Err(UNTRUSTED_CHECKOUT_URL_ERROR.to_string());
    }
    let parsed = Url::parse(trimmed).map_err(|_| UNTRUSTED_CHECKOUT_URL_ERROR.to_string())?;
    if parsed.scheme() != "https" {
        return Err(UNTRUSTED_CHECKOUT_URL_ERROR.to_string());
    }
    if !parsed.username().is_empty() || parsed.password().is_some() {
        return Err(UNTRUSTED_CHECKOUT_URL_ERROR.to_string());
    }
    if !matches!(parsed.port(), None | Some(443)) {
        return Err(UNTRUSTED_CHECKOUT_URL_ERROR.to_string());
    }
    let host_ok = matches!(
        parsed.host(),
        Some(Host::Domain(domain)) if domain.eq_ignore_ascii_case("checkout.stripe.com")
    );
    if !host_ok {
        return Err(UNTRUSTED_CHECKOUT_URL_ERROR.to_string());
    }
    let path = parsed.path();
    if !path.starts_with('/') || path.len() <= 1 || path.starts_with("//") {
        return Err(UNTRUSTED_CHECKOUT_URL_ERROR.to_string());
    }
    if parsed
        .path_segments()
        .is_some_and(|mut segs| segs.any(|seg| seg == ".."))
    {
        return Err(UNTRUSTED_CHECKOUT_URL_ERROR.to_string());
    }
    let canonical = parsed.as_str();
    if canonical.len() > MAX_CHECKOUT_URL_LEN {
        return Err(UNTRUSTED_CHECKOUT_URL_ERROR.to_string());
    }
    Ok(canonical.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn accepts_valid_stripe_checkout_urls() {
        assert_eq!(
            validate_stripe_checkout_url("https://checkout.stripe.com/c/pay/cs_live_123").unwrap(),
            "https://checkout.stripe.com/c/pay/cs_live_123"
        );
        // Canonical WHATWG output strips redundant default `:443` port.
        assert_eq!(
            validate_stripe_checkout_url("https://checkout.stripe.com:443/c/setup/cs_test_1#frag")
                .unwrap(),
            "https://checkout.stripe.com/c/setup/cs_test_1#frag"
        );
    }

    #[test]
    fn rejects_non_stripe_http_credentials_shell_chars_and_subdomains() {
        for bad in [
            "",
            "http://checkout.stripe.com/c/pay/cs_1",
            "https://checkout.stripe.com.evil.com/c/pay/cs_1",
            "https://evil.checkout.stripe.com/c/pay/cs_1",
            "https://attacker@checkout.stripe.com/c/pay/cs_1",
            "https://user:pass@checkout.stripe.com/c/pay/cs_1",
            "https://checkout.stripe.com:8443/c/pay/cs_1",
            "https://checkout.stripe.com/",
            "https://checkout.stripe.com",
            "https://checkout.stripe.com//evil.com/pay",
            "https://checkout.stripe.com/c/pay/cs_1# \" & calc.exe",
            "https://checkout.stripe.com\\@evil.com/pay",
            "https://checkout.stripe.com/c/pay/cs_1|whoami",
            "https://checkout.stripe.com/c/pay/cs_1^&calc",
            "javascript:alert(1)",
            "https://stripe.com/c/pay/cs_1",
            "https://checkout.stripe.com/c/pay/cs_1\nEvil",
        ] {
            assert!(
                validate_stripe_checkout_url(bad).is_err(),
                "expected rejection for {bad:?}"
            );
        }
    }
}
