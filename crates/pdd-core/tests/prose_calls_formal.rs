use pdd_core::discovery::preflight::{plain_markdown_calls_problems, PreflightCache};
use pdd_core::discovery::read_prompt;
use pdd_core::workspace::WorkspacePolicy;
use std::collections::HashSet;
use std::fs;

#[test]
fn calls_headings_and_fields_validate_entries() {
    let repo = tempfile::tempdir().unwrap();
    let path = "caller.prompt.md";
    let visible = HashSet::from([path.to_owned()]);
    let workspace = WorkspacePolicy::unconfigured();
    let mut mismatches = Vec::new();
    for (prefix, suffix, expects_calls) in [
        ("## Calls\n", "\n## Notes\n", true),
        ("### Calls\n", "\n### Fetch\n", true),
        ("### Peer calls\n", "\n### Fetch\n", true),
        ("### Child calls\n", "\n## Notes\n", true),
        ("### Prompt calls\n", "\n### Fetch\n", true),
        ("### Peer calls from fetch\n", "\n### Fetch\n", true),
        ("### PEER\tCALLS\n", "\n### Fetch\n", true),
        ("### Peer callſ\n", "\n### Fetch\n", true),
        ("### Calls to avoid\n", "\n### Fetch\n", true),
        ("### Callsign\n", "\n### Fetch\n", false),
        ("### Peer callsign\n", "\n### Fetch\n", false),
        ("Peer calls: ", "\n", true),
        ("- **Child calls:** ", "\n", true),
        ("**PROMPT CALLS** : ", "\n", true),
        ("Callsign: ", "\n", false),
    ] {
        for (entry, invalid) in [
            ("`calc.eval`", false),
            ("Each peer uses the input types and return contract in its owning prompt under Dependencies.", true),
        ] {
            fs::write(
                repo.path().join(path),
                format!("# Caller\n\n## Operations and ports\n\n{prefix}{entry}{suffix}Ordinary prose outside this block.\n"),
            )
            .unwrap();
            let prompt = read_prompt(repo.path(), &visible, path, &workspace).unwrap();
            let findings = plain_markdown_calls_problems(
                repo.path(),
                &visible,
                &prompt,
                &mut PreflightCache::default(),
                &workspace,
                None,
            );
            let codes: Vec<_> = findings.iter().map(|item| item.code()).collect();
            let expected: &[_] = if expects_calls && invalid {
                &["invalid-calls-syntax"]
            } else {
                &[]
            };
            if codes != expected {
                mismatches.push(format!("{prefix:?} {entry:?}: expected {expected:?}, got {codes:?}"));
            }
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}
