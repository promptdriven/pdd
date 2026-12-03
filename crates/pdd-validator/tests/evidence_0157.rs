use pdd_validator::{
    evaluate_approval_evidence, ApprovalReviewRecord, ValidationCheckRecord, ValidationEvidenceDoc,
};
use tempfile::tempdir;

#[test]
fn validation_evidence_round_trips_and_redacts_secrets() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("evidence.json");
    let doc = ValidationEvidenceDoc::build(
        "acme/app",
        Some(42),
        Some(99),
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        "main",
        true,
        vec![ValidationCheckRecord {
            name: "pdd-lint".to_string(),
            status: "pass".to_string(),
            exit_code: Some(0),
            command: Some("pdd lint --token ghp_supersecret123456789012345".to_string()),
            summary: "ok".to_string(),
            at: "2026-11-30T12:00:00Z".to_string(),
        }],
        "2026-11-30T12:00:00Z",
    );
    assert_eq!(doc.verdict(), "pass");
    assert!(doc.prompt_changed());
    assert!(
        !doc.checks()[0]
            .command
            .as_deref()
            .unwrap_or("")
            .contains("ghp_supersecret"),
        "expected secret redaction in command"
    );
    doc.save_to(&path).unwrap();
    let loaded = ValidationEvidenceDoc::load_from(&path).unwrap();
    assert_eq!(loaded.head(), doc.head());
    assert_eq!(loaded.verdict(), "pass");
}

#[test]
fn approval_evidence_rejects_stale_self_untrusted_and_blocking_reviews() {
    let head = "1111111111111111111111111111111111111111";
    let old = "2222222222222222222222222222222222222222";
    let trusted = vec!["alice".to_string(), "bob".to_string()];

    let stale_only = evaluate_approval_evidence(
        head,
        "author",
        &trusted,
        &[
            ApprovalReviewRecord {
                author: "author".to_string(),
                state: "APPROVED".to_string(),
                commit_id: head.to_string(),
                submitted_at: "2026-11-30T10:00:00Z".to_string(),
            },
            ApprovalReviewRecord {
                author: "outsider".to_string(),
                state: "APPROVED".to_string(),
                commit_id: head.to_string(),
                submitted_at: "2026-11-30T10:01:00Z".to_string(),
            },
            ApprovalReviewRecord {
                author: "alice".to_string(),
                state: "APPROVED".to_string(),
                commit_id: old.to_string(),
                submitted_at: "2026-11-30T10:02:00Z".to_string(),
            },
        ],
        1,
    );
    assert!(!stale_only.approved());
    assert_eq!(stale_only.stale_approvers(), &["alice"]);

    let fresh_ok = evaluate_approval_evidence(
        head,
        "author",
        &trusted,
        &[ApprovalReviewRecord {
            author: "bob".to_string(),
            state: "APPROVED".to_string(),
            commit_id: head.to_string(),
            submitted_at: "2026-11-30T11:00:00Z".to_string(),
        }],
        1,
    );
    assert!(fresh_ok.approved());
    assert_eq!(fresh_ok.approvers(), &["bob"]);

    let blocked = evaluate_approval_evidence(
        head,
        "author",
        &trusted,
        &[
            ApprovalReviewRecord {
                author: "bob".to_string(),
                state: "APPROVED".to_string(),
                commit_id: head.to_string(),
                submitted_at: "2026-11-30T11:00:00Z".to_string(),
            },
            ApprovalReviewRecord {
                author: "alice".to_string(),
                state: "CHANGES_REQUESTED".to_string(),
                commit_id: head.to_string(),
                submitted_at: "2026-11-30T11:05:00Z".to_string(),
            },
        ],
        1,
    );
    assert!(!blocked.approved());
    assert_eq!(blocked.blocking_reviewers(), &["alice"]);
}
