# Verification records

Owner: R1-cli

## Entity map

```mermaid
erDiagram
    VerificationRecord {
        text prompt PK
        integer schema_version
    }
    VerificationRecord ||--o{ VerificationSnapshot : stores
    VerificationRecord ..o{ StalenessWarning : informs
    StalenessWarning {
        text prompt
        text kind
    }
```

## Records

### VerificationRecord

Writer: [verification records](../prompts/cli/verification-records.prompt.md). One record per verified prompt.

| Field | Type | Req | Rules |
|---|---|---|---|
| schema_version | integer | yes | `1` for records this version writes. Leave records with higher versions intact. |
| prompt | text | yes | Repository-relative path to the prompt, using `/` separators. |
| code_verification | [VerificationSnapshot](#verificationsnapshot) | no | Evidence from the most recent complete passing code or combined run for the prompt. Omit until such a run passes. |
| prompt_verification | [VerificationSnapshot](#verificationsnapshot) | no | Evidence from the most recent complete passing hosted or combined run for the prompt. Omit until such a run passes. |

### VerificationSnapshot

Writer: [verification records](../prompts/cli/verification-records.prompt.md). File contents associated with a passing check.

| Field | Type | Req | Rules |
|---|---|---|---|
| verification_scope | text | yes | `code`, `prompt`, or `both` according to the completed command. |
| prompt_sha256 | text | yes | Lowercase 64-digit hex SHA-256 of the prompt file bytes with each CRLF pair treated as LF. |
| code_files | map of text to text | yes | Owned code paths and SHA-256 digests. Empty for the prompt snapshot since the hosted check verifies prompt behavior. |
| contracts | map of text to text | yes | Linked contract paths and SHA-256 digests of whole files, including links with section anchors. Empty when there are none. |
| stories | map of text to text | yes | Related Story paths and SHA-256 digests of whole Story files verified by the run. Empty when there are none. |
| scenarios | map of text to text | no | Related scenario JSON paths (including companions) and SHA-256 digests verified by the run. Omitted on legacy records (`None`); `pdd status` skips scenario comparison when absent, while `pdd test --stale` reports missing scenario hashes. |
| dependency_prompts | map of text to text | no | Transitive linked dependency `.prompt.md` paths and SHA-256 digests reachable from the prompt. Omitted when absent on legacy records. |
| config_files | map of text to text | no | Repository configuration files affecting execution (such as `pdd.json`) and SHA-256 digests. Omitted when absent. |
| unowned_code | map of text to text | no | Unowned product code paths and SHA-256 digests tracked for code-space snapshots. Omitted for prompt-only snapshots or when absent. |

Map keys are repository-relative file paths with `/` separators, sorted lexically. All file digests use the same CRLF normalization and format as `prompt_sha256`. The scope identifies which target verified the snapshot.

## Messages

### StalenessWarning

Status reports one warning per affected prompt and change kind.

| Field | Type | Req | Rules |
|---|---|---|---|
| prompt | text | yes | Same path format as [VerificationRecord](#verificationrecord). |
| kind | text | yes | `prompt`, `code`, `contract`, `story`, or `scenario`. |
| paths | list of text | yes | Sorted, unique paths that changed, appeared, or disappeared. |
| message | text | yes | Action to take, as specified by the verification records prompt. |
