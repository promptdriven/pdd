# Security policy

## Report a vulnerability privately

Use the [GitHub private advisory form](https://github.com/promptdriven/pdd/security/advisories/new) to reach the maintainers through GitHub Security Advisories (GHSA). If the form is unavailable or you need an alternate secure channel, contact **security@promptdriven.ai**. Use public issues for ordinary bugs. Keep suspected vulnerabilities, credentials, private prompts, logs and affected user data out of public issues, discussions and pull requests. [GitHub private reporting guidance](https://docs.github.com/en/code-security/how-tos/report-and-fix-vulnerabilities/report-privately)

Include the affected version, channel and platform, the relevant feature or artifact, observed and expected behavior, and practical impact. Redact secrets and personal data. Prefer a minimal, synthetic example in an environment you control. Share sensitive supporting material only through the agreed private channel.

## Response and coordinated disclosure

| Event | Target after receipt |
| --- | --- |
| Acknowledge and assign a primary responder | Within 2 business days |
| Provide an initial scope and severity assessment, or request missing information | Within 5 business days |
| Send progress updates on open confirmed reports | At least every 7 calendar days |
| Agree on a disclosure date or propose an extension | Within 30 calendar days |

The assigned responder tracks severity, affected artifacts and versions, and next actions in the private case. The backup responder takes over when the primary is unavailable or conflicted. Maintainers prioritize credible active compromise or material release integrity issues, including earlier mitigations or notice where needed to protect users. A fix date depends on impact, testing, and any upstream dependencies.

Maintainers coordinate a patch and disclosure with the reporter and relevant upstream or distribution contacts on a need-to-know basis. Use restricted review for embargoed fixes and require independent review and the project's release checks. After coordinated publication, give affected and repaired versions, concrete upgrade or mitigation steps, and reporter credit with consent. Publish a GHSA when appropriate and request or coordinate a CVE where eligible. If a release may be compromised, the advisory identifies affected channels and the trusted recovery path.

## Supported releases and provenance

Security fixes target the latest release in the GitHub `alpha-v0.2.x` series and its corresponding `0.2.x` PyPI and npm builds. Earlier patches in the series should upgrade to the latest patched build. Older release lines, including the legacy Python `0.0.x` series, receive best-effort triage and have no scheduled backports. Maintainers announce support changes and upgrade paths in release notes.

Match the version and artifact to the official GitHub release and package registry. For `pdd-cli` on PyPI, inspect the file-level provenance and check that the publisher identity, source revision, and artifact digest match the intended release. Trusted Publishing uses OIDC and can produce attestations. The documented token fallback publishes without those attestations, so check each file you intend to verify. [PDD releases](https://github.com/promptdriven/pdd/releases), [PyPI files and attestations](https://pypi.org/project/pdd-cli/#files), [Release workflow](https://github.com/promptdriven/pdd/blob/main/.github/workflows/release.yml)

## AI-agent execution and sandboxing

This policy covers the public PDD CLI, its bundled workflow code and skills, and its official artifacts. Reports can include a failure to honor a documented approval gate or access boundary, unexpected secret exposure or network activity, or loss of release integrity. Identify the provider, execution mode, and intended filesystem, network and credential policy using redacted configuration. Report suspected issues in third-party providers through their respective security channels and include the PDD integration impact here if relevant.

A Git worktree isolates changes to a checkout. Enforcement of process, filesystem, credential and network boundaries depends on the agent and execution environment. Use an environment with explicit permissions, isolated credentials, and human review for privileged actions. The repository's observe workflow retains maintainer control over merges and treats changes to protected paths as sensitive. [WORKFLOW.md](WORKFLOW.md), [REVIEW.md](REVIEW.md)
