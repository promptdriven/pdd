//! End-to-end coverage-evidence fixtures for ENG-025 Phase 1.
//!
//! All reports are synthetic LCOV text; the repository has no trusted coverage
//! artifact to reuse. The tests exercise the public flow
//! `parse_lcov -> evaluate_coverage` and never mutate the source tree.

use pdd_prove::coverage_evidence::{
    evaluate_coverage, parse_lcov, parse_lcov_file, AggregateLineClass, ChangedLines,
    CoverageReport, CoverageRequest, EvidenceProvenance, ExecutableLines, LcovParseOptions,
    LineEvidenceClass, LineIndex, ReportState, SourceFileId, SuiteKind,
};
use std::collections::BTreeMap;
use std::path::Path;

fn parse(root: &str, suite: &str, kind: SuiteKind, text: &str) -> CoverageReport {
    parse_lcov(
        text,
        LcovParseOptions::new(Path::new(root), EvidenceProvenance::new(suite, kind)),
    )
}

fn changed(entries: &[(&str, &[u32])]) -> ChangedLines {
    let mut index = LineIndex::new();
    for (path, lines) in entries {
        let file = SourceFileId::new(*path).expect("fixture path");
        for &line in *lines {
            index.insert(file.clone(), line);
        }
    }
    ChangedLines::from_index(index)
}

fn executable(entries: &[(&str, &[u32])]) -> ExecutableLines {
    let mut index = LineIndex::new();
    for (path, lines) in entries {
        let file = SourceFileId::new(*path).expect("fixture path");
        for &line in *lines {
            index.insert(file.clone(), line);
        }
    }
    ExecutableLines::from_index(index)
}

fn evaluate(
    reports: &[CoverageReport],
    changed: &ChangedLines,
    executable: Option<&ExecutableLines>,
) -> pdd_prove::coverage_evidence::CoverageEvaluation {
    evaluate_coverage(CoverageRequest {
        reports,
        changed,
        executable,
    })
}

#[test]
fn fully_covered_change_keeps_both_suite_provenances() {
    let ordinary = parse(
        "/repo",
        "unit",
        SuiteKind::Ordinary,
        "SF:src/a.rs\nDA:12,1\nend_of_record\n",
    );
    let vector = parse(
        "/repo",
        "vector-rounding",
        SuiteKind::Vector,
        "SF:src/a.rs\nDA:12,4\nend_of_record\n",
    );
    let changed = changed(&[("src/a.rs", &[12])]);
    let evaluation = evaluate(&[ordinary, vector], &changed, None);
    assert_eq!(evaluation.summary.covered, 1);
    assert_eq!(evaluation.summary.line_coverage_basis_points, Some(10_000));
    let line = &evaluation.lines[0];
    assert_eq!(line.class, AggregateLineClass::Covered);
    assert_eq!(line.suites.len(), 2);
    assert_eq!(line.suites[0].suite, "unit");
    assert_eq!(line.suites[1].suite, "vector-rounding");
    assert_eq!(line.suites[1].hits, Some(4));
}

#[test]
fn partially_covered_change_separates_covered_uncovered_and_not_listed() {
    let report = parse(
        "/repo",
        "unit",
        SuiteKind::Ordinary,
        "SF:src/a.rs\nDA:5,1\nDA:6,0\nend_of_record\n",
    );
    let changed = changed(&[("src/a.rs", &[5, 6, 7])]);
    let evaluation = evaluate(&[report], &changed, None);
    assert_eq!(evaluation.summary.covered, 1);
    assert_eq!(evaluation.summary.uncovered, 1);
    assert_eq!(evaluation.summary.not_listed, 1);
    assert_eq!(evaluation.lines[0].class, AggregateLineClass::Covered);
    assert_eq!(evaluation.lines[1].class, AggregateLineClass::Uncovered);
    assert_eq!(evaluation.lines[2].class, AggregateLineClass::NotListed);
    // A missing line never enters the uncovered count.
    assert_eq!(evaluation.summary.uncovered, 1);
}

#[test]
fn non_executable_changed_line_needs_the_explicit_map() {
    let report = parse(
        "/repo",
        "unit",
        SuiteKind::Ordinary,
        "SF:src/a.rs\nDA:10,1\nend_of_record\n",
    );
    let changed = changed(&[("src/a.rs", &[10, 11])]);
    let without_map = evaluate(&[report.clone()], &changed, None);
    assert_eq!(without_map.lines[1].class, AggregateLineClass::NotListed);

    let map = executable(&[("src/a.rs", &[10])]);
    let with_map = evaluate(&[report], &changed, Some(&map));
    assert_eq!(with_map.lines[1].class, AggregateLineClass::NonExecutable);
    assert_eq!(with_map.summary.non_executable, 1);
}

#[test]
fn multiple_suite_reports_conflict_instead_of_merging() {
    let ordinary = parse(
        "/repo",
        "unit",
        SuiteKind::Ordinary,
        "SF:src/a.rs\nDA:3,1\nend_of_record\n",
    );
    let formal = parse(
        "/repo",
        "formal-billing",
        SuiteKind::Formal,
        "SF:src/a.rs\nDA:3,0\nend_of_record\n",
    );
    let changed = changed(&[("src/a.rs", &[3])]);
    let evaluation = evaluate(&[ordinary, formal], &changed, None);
    assert_eq!(evaluation.lines[0].class, AggregateLineClass::Conflicting);
    assert_eq!(evaluation.summary.conflicting, 1);
    assert_eq!(evaluation.summary.covered, 0);
    assert_eq!(evaluation.summary.uncovered, 0);
    assert_eq!(evaluation.summary.line_coverage_basis_points, None);
    assert_eq!(
        evaluation.lines[0].suites[0].class,
        LineEvidenceClass::Covered
    );
    assert_eq!(
        evaluation.lines[0].suites[1].class,
        LineEvidenceClass::UncoveredExecutable
    );
}

#[test]
fn duplicate_and_invalid_records_stay_explicit() {
    let report = parse(
        "/repo",
        "unit",
        SuiteKind::Ordinary,
        "SF:src/a.rs\nDA:7,2\nDA:7,3\nDA:0,1\nDA:nope,1\nLF:3\nLH:2\nend_of_record\nSF:src/a.rs\nDA:8,1\nend_of_record\n",
    );
    assert_eq!(report.state, ReportState::Available);
    let entry = report
        .files
        .get(&SourceFileId::new("src/a.rs").unwrap())
        .unwrap();
    assert_eq!(entry.record_count, 2);
    assert_eq!(entry.lines.get(&7).unwrap().hits, 5);
    assert!(entry.lines.contains_key(&8));
    assert_eq!(entry.claimed, None);
    assert!(!report.diagnostics.is_empty());
    assert!(report.is_mismatched());
}

#[test]
fn path_aliases_are_one_identity_and_missing_files_stay_missing() {
    let report = parse(
        "/repo",
        "unit",
        SuiteKind::Ordinary,
        "SF:./src/a.rs\nDA:1,1\nend_of_record\nSF:src\\a.rs\nDA:2,1\nend_of_record\n",
    );
    let changed = changed(&[("src/a.rs", &[1, 2]), ("src/b.rs", &[1])]);
    let evaluation = evaluate(&[report], &changed, None);
    assert_eq!(evaluation.lines[0].class, AggregateLineClass::Covered);
    assert_eq!(evaluation.lines[1].class, AggregateLineClass::Covered);
    assert_eq!(evaluation.lines[2].class, AggregateLineClass::FileMissing);
    assert_eq!(evaluation.summary.file_missing, 1);
}

#[test]
fn out_of_repo_source_is_rejected_not_remapped() {
    let report = parse(
        "/repo",
        "unit",
        SuiteKind::Ordinary,
        "SF:/other/machine/pdd/src/a.rs\nDA:1,1\nend_of_record\n",
    );
    assert!(report.files.is_empty());
    assert_eq!(report.rejected_sources.len(), 1);
    assert!(matches!(report.state, ReportState::Invalid { .. }));
    let changed = changed(&[("src/a.rs", &[1])]);
    let evaluation = evaluate(&[report], &changed, None);
    assert_eq!(evaluation.lines[0].class, AggregateLineClass::Unavailable);
}

#[test]
fn unavailable_report_is_explicit_unknown_evidence() {
    let report = CoverageReport::unavailable(
        EvidenceProvenance::new("formal-billing", SuiteKind::Formal),
        "the formal suite produced no coverage report",
    );
    let changed = changed(&[("src/a.rs", &[1])]);
    let evaluation = evaluate(&[report], &changed, None);
    assert_eq!(evaluation.summary.suites_unavailable, 1);
    assert_eq!(evaluation.summary.unavailable, 1);
    assert_eq!(evaluation.lines[0].class, AggregateLineClass::Unavailable);
    assert_eq!(evaluation.suites[0].counts.unknown, 1);
}

#[test]
fn large_report_is_bounded_and_deterministic() {
    let mut text = String::from("SF:src/big.rs\n");
    for line in 1..=50_000u32 {
        text.push_str(&format!("DA:{line},{}\n", line % 2));
    }
    text.push_str("end_of_record\n");
    let first = parse("/repo", "unit", SuiteKind::Ordinary, &text);
    let second = parse("/repo", "unit", SuiteKind::Ordinary, &text);
    assert_eq!(first, second);
    let changed = changed(&[("src/big.rs", &[1, 2, 50_001])]);
    let evaluation = evaluate(&[first], &changed, None);
    assert_eq!(evaluation.lines[0].class, AggregateLineClass::Covered);
    assert_eq!(evaluation.lines[1].class, AggregateLineClass::Uncovered);
    assert_eq!(evaluation.lines[2].class, AggregateLineClass::NotListed);
}

#[test]
fn json_output_is_stable_and_round_trips() {
    let ordinary = parse(
        "/repo",
        "unit",
        SuiteKind::Ordinary,
        "SF:src/a.rs\nDA:1,1\nDA:2,0\nend_of_record\n",
    );
    let changed = changed(&[("src/a.rs", &[1, 2, 3])]);
    let evaluation = evaluate(&[ordinary], &changed, None);
    let first = serde_json::to_string(&evaluation).unwrap();
    let second = serde_json::to_string(&evaluate(
        &[parse(
            "/repo",
            "unit",
            SuiteKind::Ordinary,
            "SF:src/a.rs\nDA:1,1\nDA:2,0\nend_of_record\n",
        )],
        &changed,
        None,
    ))
    .unwrap();
    assert_eq!(first, second);
    let round_trip: pdd_prove::coverage_evidence::CoverageEvaluation =
        serde_json::from_str(&first).unwrap();
    assert_eq!(round_trip, evaluation);
}

#[test]
fn reads_a_report_file_and_keeps_provenance() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("coverage.info");
    std::fs::write(&path, "SF:src/a.rs\nDA:1,1\nend_of_record\n").unwrap();
    let provenance = EvidenceProvenance::new("unit", SuiteKind::Ordinary)
        .with_report_path(path.display().to_string());
    let report = parse_lcov_file(&path, LcovParseOptions::new(dir.path(), provenance.clone()));
    assert_eq!(report.state, ReportState::Available);
    assert_eq!(report.provenance, provenance);
    assert_eq!(report.files.len(), 1);
}

#[test]
fn changed_line_input_normalizes_aliases_and_rejects_outside_paths() {
    let mut raw: BTreeMap<String, Vec<u32>> = BTreeMap::new();
    raw.insert("./src/a.rs".to_string(), vec![1, 2]);
    raw.insert("/outside/b.rs".to_string(), vec![1]);
    let (index, rejected) =
        pdd_prove::coverage_evidence::normalize_changed_lines(&raw, Path::new("/repo"));
    assert_eq!(index.len(), 2);
    assert_eq!(rejected.len(), 1);
}
