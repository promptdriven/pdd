# Verify AI lint quotes, categories, and second-eyes gate

As a developer reviewing `pdd lint --ai` findings, I want candidate findings to preserve `contracts`, `coverage`, and `security` categories, verify quotes and cross-file quotes on disk, and trigger the second-eyes verifier on ambiguous results, so that verified findings stay accurately labeled and hallucinations are dropped.

## Acceptance criteria

1. **preserves-coverage-and-security-categories** Verifying findings with real quotes on disk keeps `coverage` and `security` categories intact and maps legacy `trace` and `abuse` aliases without coercing them to `contracts`.
2. **drops-unverified-and-short-quotes** Candidates with fabricated quotes or 6-character fragments of longer lines are dropped and counted in `dropped`.
3. **verifies-cross-file-quotes** A cross-file finding is kept only when quotes verify in both `file` and `cross_file`; a fabricated `cross_file_quote` drops the finding.
4. **skips-verifier-on-empty-or-single-high** `should_run_second_eyes_verifier` returns `false` for zero findings and for one `high` finding.
5. **runs-verifier-on-medium-or-multiple** `should_run_second_eyes_verifier` returns `true` for one `medium` finding and for two `high` findings.

```pdd-boundary
prompts/cli/ai-lint.prompt.md
```
