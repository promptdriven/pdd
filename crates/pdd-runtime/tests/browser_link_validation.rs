//! Exhaustive & finite-grid formal validation tests for `valid_browser_link`,
//! `is_safe_http_browser_url`, and `refused_browser_link_message`.

use pdd_runtime::{
    is_safe_http_browser_url, refused_browser_link_message, valid_browser_link, BrowserLinkKind,
};

#[test]
fn valid_try_and_report_links_match_js_valid_link_contract() {
    let https_origin = "https://runtime.promptdriven.ai";
    let local_origin = "http://127.0.0.1:41234";

    // Valid Try URLs
    assert_eq!(
        valid_browser_link(
            "https://runtime.promptdriven.ai/s/abc_123-XYZ/",
            https_origin,
            BrowserLinkKind::Try,
        ),
        Some("https://runtime.promptdriven.ai/s/abc_123-XYZ/".to_string())
    );
    assert_eq!(
        valid_browser_link(
            "http://127.0.0.1:41234/s/tok-1/",
            local_origin,
            BrowserLinkKind::Try,
        ),
        Some("http://127.0.0.1:41234/s/tok-1/".to_string())
    );
    // Explicit default port normalizes identically to origin
    assert_eq!(
        valid_browser_link(
            "https://runtime.promptdriven.ai:443/s/tok_1/",
            https_origin,
            BrowserLinkKind::Try,
        ),
        Some("https://runtime.promptdriven.ai/s/tok_1/".to_string())
    );
    // Allowed ?tab=... and #agent=... on Try links
    for tab in ["call", "screen", "terminal", "world"] {
        let u = format!("https://runtime.promptdriven.ai/s/tok_1/?tab={tab}");
        assert_eq!(
            valid_browser_link(&u, https_origin, BrowserLinkKind::Try),
            Some(u)
        );
    }
    assert_eq!(
        valid_browser_link(
            "https://runtime.promptdriven.ai/s/tok_1/#agent=key_123-abc.9",
            https_origin,
            BrowserLinkKind::Try,
        ),
        Some("https://runtime.promptdriven.ai/s/tok_1/#agent=key_123-abc.9".to_string())
    );
    assert_eq!(
        valid_browser_link(
            "https://runtime.promptdriven.ai/s/tok_1/?tab=screen#agent=key_123",
            https_origin,
            BrowserLinkKind::Try,
        ),
        Some("https://runtime.promptdriven.ai/s/tok_1/?tab=screen#agent=key_123".to_string())
    );

    // Valid Report URLs
    assert_eq!(
        valid_browser_link(
            "https://runtime.promptdriven.ai/r/rep_1.2-abc",
            https_origin,
            BrowserLinkKind::Report,
        ),
        Some("https://runtime.promptdriven.ai/r/rep_1.2-abc".to_string())
    );
    assert_eq!(
        valid_browser_link(
            "http://127.0.0.1:41234/r/report-99",
            local_origin,
            BrowserLinkKind::Report,
        ),
        Some("http://127.0.0.1:41234/r/report-99".to_string())
    );
}

#[test]
fn valid_browser_link_rejects_malicious_schemes_cross_origins_userinfo_paths_and_params() {
    let origin = "https://runtime.promptdriven.ai";

    let bad_try_urls = [
        "",
        " ",
        "javascript:alert(1)",
        "file:///etc/passwd",
        "data:text/html,<script>alert(1)</script>",
        "ftp://runtime.promptdriven.ai/s/tok/",
        "http://runtime.promptdriven.ai/s/tok/", // scheme mismatch
        "https://evil.example/s/tok/",           // cross-origin
        "https://runtime.promptdriven.ai.evil.example/s/tok/",
        "https://runtime.promptdriven.ai:8443/s/tok/", // port mismatch
        "https://user:pass@runtime.promptdriven.ai/s/tok/", // userinfo
        "https://runtime.promptdriven.ai@evil.example/s/tok/",
        "https://runtime.promptdriven.ai/s/tok", // missing trailing slash
        "https://runtime.promptdriven.ai/s/",    // empty token
        "https://runtime.promptdriven.ai/s/tok/extra", // extra path segment
        "https://runtime.promptdriven.ai/try/tok", // unexpected prefix
        "https://runtime.promptdriven.ai/r/tok", // report path for try kind
        "https://runtime.promptdriven.ai/s/a/../b/", // dot segment
        "https://runtime.promptdriven.ai/s/tok/?tab=evil",
        "https://runtime.promptdriven.ai/s/tok/?next=https://evil.example",
        "https://runtime.promptdriven.ai/s/tok/?",
        "https://runtime.promptdriven.ai/s/tok/#",
        "https://runtime.promptdriven.ai/s/tok/#other=1",
        "https://runtime.promptdriven.ai/s/tok/#agent=bad%20space",
        "https://runtime.promptdriven.ai/s/tok/\n",
        "https://runtime.promptdriven.ai\\s\\tok\\",
    ];
    for raw in bad_try_urls {
        assert_eq!(
            valid_browser_link(raw, origin, BrowserLinkKind::Try),
            None,
            "Try validator must reject {raw:?}"
        );
    }

    let bad_report_urls = [
        "",
        "javascript:alert(1)",
        "file:///etc/passwd",
        "http://runtime.promptdriven.ai/r/rep1", // scheme mismatch
        "https://evil.example/r/rep1",           // cross-origin
        "https://user@runtime.promptdriven.ai/r/rep1",
        "https://runtime.promptdriven.ai/r/",
        "https://runtime.promptdriven.ai/r/.",
        "https://runtime.promptdriven.ai/r/..",
        "https://runtime.promptdriven.ai/r/a/../b",
        "https://runtime.promptdriven.ai/r/rep1/",
        "https://runtime.promptdriven.ai/s/rep1/",
        "https://runtime.promptdriven.ai/r/rep1?tab=screen",
        "https://runtime.promptdriven.ai/r/rep1#agent=abc",
        "https://runtime.promptdriven.ai/r/rep1?",
        "https://runtime.promptdriven.ai/r/rep1#",
        "https://runtime.promptdriven.ai/r/rep\r\n1",
    ];
    for raw in bad_report_urls {
        assert_eq!(
            valid_browser_link(raw, origin, BrowserLinkKind::Report),
            None,
            "Report validator must reject {raw:?}"
        );
    }
}

#[test]
fn formal_finite_grid_same_origin_invariant_for_valid_browser_link() {
    let origins = [
        "https://runtime.promptdriven.ai",
        "http://127.0.0.1:8080",
        "http://localhost:3000",
    ];
    let schemes = ["https", "http", "javascript", "file", "ftp"];
    let hosts = [
        "runtime.promptdriven.ai",
        "127.0.0.1:8080",
        "127.0.0.1:9999",
        "localhost:3000",
        "evil.example",
    ];
    let paths = [
        "/s/tok_1/",
        "/s/tok_1",
        "/r/rep_1.2",
        "/r/..",
        "/admin",
        "/s/tok_1/?tab=screen",
        "/s/tok_1/?next=evil",
        "/s/tok_1/#agent=k1",
        "/s/tok_1/#x=1",
    ];
    for origin in origins {
        let base = url::Url::parse(origin).unwrap();
        for scheme in schemes {
            for host in hosts {
                for path in paths {
                    let cand = format!("{scheme}://{host}{path}");
                    for kind in [BrowserLinkKind::Try, BrowserLinkKind::Report] {
                        if let Some(out) = valid_browser_link(&cand, origin, kind) {
                            let parsed = url::Url::parse(&out).unwrap();
                            assert!(matches!(parsed.scheme(), "http" | "https"));
                            assert_eq!(parsed.scheme(), base.scheme());
                            assert_eq!(parsed.host_str(), base.host_str());
                            assert_eq!(
                                parsed.port_or_known_default(),
                                base.port_or_known_default()
                            );
                            assert!(parsed.username().is_empty());
                            assert!(parsed.password().is_none());
                            assert!(is_safe_http_browser_url(&out));
                            match kind {
                                BrowserLinkKind::Try => {
                                    assert!(parsed.path().starts_with("/s/"));
                                    assert!(parsed.path().ends_with('/'));
                                }
                                BrowserLinkKind::Report => {
                                    assert!(parsed.path().starts_with("/r/"));
                                    assert!(parsed.query().is_none());
                                    assert!(parsed.fragment().is_none());
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn refused_browser_link_message_hides_secret_token_and_reports_origin_mismatch() {
    let origin = "https://runtime.promptdriven.ai";
    let cross = refused_browser_link_message("https://evil.example/s/secret_tok_999/", origin);
    assert!(cross.contains("https://evil.example"));
    assert!(cross.contains(origin));
    assert!(!cross.contains("secret_tok_999"));

    let bad_scheme = refused_browser_link_message("javascript:alert(1)", origin);
    assert!(bad_scheme.contains("Try link refused"));
    assert!(!bad_scheme.contains("javascript"));
}
