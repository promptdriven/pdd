use pdd_autopilot::providers::select_reviewer_provider;
use pdd_autopilot::workflow::{
    parse_yaml_frontmatter, read_bundled_playbook, validate_workflow_config,
};

#[test]
fn configured_reviewer_wins_for_all_installed_sets() {
    let (raw, _) = parse_yaml_frontmatter(read_bundled_playbook("WORKFLOW.md").unwrap()).unwrap();
    let mut config = validate_workflow_config(&raw).unwrap();
    let names = ["codex", "claude", "agy", "gemini"];
    for builder in names {
        let family = &config.providers.entries[builder].family;
        for preferred in names {
            config.providers.reviewer = preferred.into();
            for mask in 0..(1 << names.len()) {
                let available: Vec<_> = names
                    .iter()
                    .enumerate()
                    .filter(|(index, _)| mask & (1 << index) != 0)
                    .map(|(_, name)| name.to_string())
                    .collect();
                for mode in ["observe", "auto"] {
                    for allow_same in [false, true] {
                        let result = select_reviewer_provider(
                            &config,
                            Some(builder),
                            Some(mode),
                            Some(allow_same),
                            Some(&available),
                        );
                        if !available.iter().any(|name| name == preferred) {
                            assert!(result.is_err());
                        } else {
                            let chosen = result.unwrap();
                            assert_eq!(chosen.reviewer_name, preferred);
                            assert_eq!(chosen.cross_family, chosen.provider.family != *family);
                        }
                    }
                }
            }
        }
    }
}
