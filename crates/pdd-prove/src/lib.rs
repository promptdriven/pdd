pub mod coverage_evidence;
pub mod detect;
mod focused_tests;
pub mod formal;
pub mod polyglot;
pub mod runner;
mod script_trust;
pub mod stuck_watch;
pub mod test_isolation;

pub use coverage_evidence::{
    basis_points, evaluate_coverage, normalize_changed_lines, parse_lcov, parse_lcov_file,
    AggregateLineClass, BranchHits, BranchKey, ChangedLineAggregate, ChangedLines,
    CoverageDiagnostic, CoverageDiagnosticKind, CoverageEvaluation, CoverageReport,
    CoverageRequest, CoverageSummary, EvidenceProvenance, ExecutableLines, FileCoverage,
    FunctionRecord, LcovLimits, LcovParseOptions, LineEvidenceClass, LineHits, PathRejection,
    RejectedSource, ReportCounts, ReportState, SourceFileId, SuiteEvidence, SuiteKind,
    SuiteLineClass, SuiteLineCounts, SuiteLineEvidence,
};
pub use formal::{
    discover_formal_scope, inspect_formal_file_binding, is_production_code_file,
    run_formal_verification, verify_formal_mutation_control, FormalBinding, FormalFileResult,
    FormalProofRecord, FormalScope, FormalVerificationRequest, FormalVerificationResult,
    InvariantRule, MutationControlResult,
};
pub use polyglot::{
    build_runner_env, build_runner_invocation, detect_test_runner, extract_test_cases,
    normalize_runner_kind, parse_cargo_report, parse_go_json_report, parse_junit_xml,
    parse_pytest_verbose_report, parse_tap_report, parse_test_summary_output,
    parse_vitest_verbose_report, resolve_pytest_binary, DetectedTestRunner, ParsedReport,
    RunnerInvocation, TestCaseRecord, TestCounts, TEST_RUNNER_KINDS,
};
pub use runner::{
    detect_repo_test_command, detect_repo_test_command_with_env,
    detect_repo_test_command_with_probe, run_prove, run_prove_with_options, ProveOptions,
    ProveOutput, ProveRequest, EXIT_FAILED, EXIT_NOT_PROVED, EXIT_PROVED, EXIT_USAGE,
    OUTCOME_FAILED, OUTCOME_NOT_PROVED, OUTCOME_PROVED,
};
