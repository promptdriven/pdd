// Prompt: prompts/cli/herdr-resume.prompt.md

use std::collections::BTreeMap;

pub(super) struct Pane<'a> {
    pub socket: &'a str,
    pub id: &'a str,
}

impl<'a> Pane<'a> {
    pub fn from_env(env: &'a BTreeMap<String, String>) -> Option<Self> {
        let socket = env.get("HERDR_SOCKET_PATH")?;
        let id = env.get("HERDR_PANE_ID")?;
        (cfg!(unix) && env.get("HERDR_ENV")? == "1" && !socket.is_empty() && !id.is_empty())
            .then_some(Self { socket, id })
    }

    pub fn resume_argv<'b>(&self, agent: &'b str, id: &'b str) -> Option<[&'b str; 4]> {
        let flag = match agent {
            "claude" => "--resume",
            "codex" => "resume",
            "agy" => "--conversation",
            _ => return None,
        };
        let argv = ["pdd", agent, flag, id];
        if id.is_empty()
            || id.starts_with('-')
            || id
                .chars()
                .any(|c| c == '\'' || c.is_whitespace() || c.is_control())
            || argv.iter().map(|arg| arg.len()).sum::<usize>() > 8192
        {
            return None;
        }
        Some(argv)
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn requires_a_complete_pane() {
        for enabled in ["", "0", "1", "true"] {
            for path in ["", "socket"] {
                for pane in ["", "pane"] {
                    let mut env = BTreeMap::from([
                        ("HERDR_ENV".into(), enabled.into()),
                        ("HERDR_SOCKET_PATH".into(), path.into()),
                        ("HERDR_PANE_ID".into(), pane.into()),
                    ]);
                    assert_eq!(
                        Pane::from_env(&env).is_some(),
                        enabled == "1" && path == "socket" && pane == "pane"
                    );
                    env.remove("HERDR_SOCKET_PATH");
                    assert!(Pane::from_env(&env).is_none());
                }
            }
        }
    }

    #[test]
    fn only_the_four_resume_arguments_with_a_safe_bounded_id() {
        let pane = Pane {
            socket: "socket",
            id: "pane",
        };
        for (agent, flag) in [
            ("claude", "--resume"),
            ("codex", "resume"),
            ("agy", "--conversation"),
        ] {
            let id = format!("{agent}-42");
            assert_eq!(
                pane.resume_argv(agent, &id),
                Some(["pdd", agent, flag, id.as_str()])
            );
            for bad in ["", "-x", "a'b", "a b", "a\u{2003}", "a\x00", "a\u{85}"] {
                assert!(pane.resume_argv(agent, bad).is_none());
            }
            let limit = 8192 - 3 - agent.len() - flag.len();
            let full = "é".repeat(limit / 2) + &"x".repeat(limit % 2);
            assert!(pane.resume_argv(agent, &full).is_some());
            assert!(pane.resume_argv(agent, &(full + "x")).is_none());
        }
        assert!(pane.resume_argv("other", "42").is_none());
    }
}
