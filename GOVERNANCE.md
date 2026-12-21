# PDD project governance

The public PDD CLI and its specifications, tests, and release tooling are maintained for their users and contributors under the [MIT license](LICENSE). Prompt Driven, Inc. provides stewardship and infrastructure. Project decisions follow the process below regardless of who employs or funds a participant. The project publishes decisions, affiliation disclosures, and entry criteria so that unaffiliated contributors can participate in stewardship.

## Participation and decision rights

| Role | Responsibilities and path into the role |
| --- | --- |
| User | Use PDD, file issues and share use cases or feedback. Everyone can participate in public discussion under the [Code of Conduct](CODE_OF_CONDUCT.md). |
| Contributor | Submit code, specifications, tests, documentation, translations, or other sustained project work. Follow [CONTRIBUTING.md](CONTRIBUTING.md). |
| Reviewer | Review in an area of expertise and record evidence against [REVIEW.md](REVIEW.md). A maintainer may nominate a contributor with a record of substantive work and constructive review. Maintainers approve the nomination after public comment. |
| Maintainer | Own a documented area, mentor reviewers, triage issues and approve changes within the review and merge rules. Steering appoints reviewers with a record of sound decisions, reliable follow-through and demonstrated readiness for the responsibilities. Release and security access require separate, scoped assignments. |
| Technical Steering Committee | Own the charter, project-wide technical direction, cross-area RFCs and appeals. Maintainers elect or renew steering members for staggered one-year terms after public nomination and comment. Any qualifying maintainer may stand for election. |

Review and maintainer nominations include public examples of the candidate's work, the proposed scope, consent and affiliation. Allow at least seven calendar days of public comment. Appointments require a majority of the eligible, unrecused deciding body with a majority of its eligible members participating. Conflicted candidates do not vote on their own roles. Publish the outcome and scope. Removal or role reduction uses the same decision process, with notice and a chance to respond. Sensitive conduct and security information stays private. Temporary access suspension can be handled under the security or conduct process pending review.

## Technical steering

Steering aims for three or more members and representation from multiple affiliations, with at most half the seats held by any one organization or group under common control. Publish the roster, terms, affiliations, responsibilities and vacancies in the project decision log. Each member has one vote. Funding and employment confer no automatic seat or vote. **Bootstrapping the initial Steering roster:** The founding Steering slate (minimum three seats, quorum three) is seated by public nomination (at least 14 calendar days open for community nominations and comment) followed by ratification by all existing active Maintainers; until that initial three-seat slate is seated, Prompt Driven, Inc.'s interim maintainers hold strictly bounded routine maintenance authority (releases, CI, bugfixes, triage) and cannot adopt binding specification or charter changes.

Until a qualifying Steering roster exists, publish the interim maintainers, their affiliations and current authority. Interim maintainers may keep releases, triage and routine maintenance moving and solicit candidates publicly. Refer binding specification, policy or charter changes to a quorum of a qualifying Steering roster. For a time-sensitive security fix, an unconflicted maintainer and a second authorized reviewer may approve the minimal protective change, with a redacted decision record and subsequent Steering review.

Seek consensus in public. If objections remain after the comment period, require participation by a majority of eligible, unrecused Steering members and approval by a majority of all eligible, unrecused members. Changes to governance require approval from two-thirds of eligible, unrecused members. If recusals leave fewer than two eligible Steering members, defer the binding decision while vacancies are filled or ask unconflicted external reviewers for public recommendations. An appeal identifies new evidence or a process concern in the decision record and is reviewed by unconflicted Steering members.

## RFCs and decision records

1. Open a public issue or RFC for new or breaking specification changes, compatibility or deprecation policy, major workflow permission changes, or a cross-project commitment. Document the problem, affected users and implementations, alternatives, compatibility and migration, security and privacy impact, and reproducible acceptance criteria.
2. Assign a maintainer sponsor and give at least 14 calendar days for feedback. Invite affected downstream users and independent implementers to review. Share safe acceptance fixtures and record the disposition of substantive feedback. Use the private [security process](SECURITY.md) for embargoed material.
3. Steering records acceptance, rejection or deferral, naming the decision-makers, affiliations and recusals, rationale, dissent, compatibility window, and follow-up owners and dates. Link the RFC, acceptance evidence and implementation PR in the public decision log. Publish a redacted entry when confidentiality permits.
4. Apply the existing contribution and merge rules to implementation. Update owning prompts or stories with changed behavior, include tests and actual results, and require the project's full suite and maintainer review before merge. An RFC decision authorizes the contract, and the PR review verifies the implementation. [CONTRIBUTING.md](CONTRIBUTING.md), [REVIEW.md](REVIEW.md), [WORKFLOW.md](WORKFLOW.md)

## Conflicts, succession and accountability

Disclose material employment, funding, ownership, customer and personal ties when nominated and when they affect a decision. A conflicted participant may supply factual context on request and must recuse from deciding, voting or approving the item. The record gives the nature of the conflict and the recusal with minimum necessary detail. The unconflicted decision-makers determine disputed recusals.

Maintain a primary and backup for releases, security intake, and repository and registry administration. On a transition, document open obligations, rehearse release and incident responsibilities, verify that the successor can operate with least-privilege access, and revoke or rotate departing access. For emergencies, the remaining maintainers record temporary assignments subject to Steering review. Keep credentials in the approved secure systems and expose only role ownership and handoff status publicly.

Publish periodic summaries of contributor onboarding, decision participation by affiliation, maintainer coverage, release verification, and security response performance using aggregate data. Publish monthly outcomes and evidence for funded security work if agreed to in the grant. Invite independent contributors to review the charter and verify public deliverables. Track commitments through public issues and keep private reporter information out of summaries.
