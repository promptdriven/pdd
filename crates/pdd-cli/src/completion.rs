// Prompt: prompts/cli/completion.prompt.md

//! Shell tab-completion generator for bash and zsh.

use crate::catalog::{public_command_routes, OperandType};
use std::collections::BTreeSet;

fn add(entries: &mut Vec<(String, BTreeSet<String>)>, key: &str, value: &str) {
    if let Some((_, set)) = entries.iter_mut().find(|(k, _)| k == key) {
        set.insert(value.to_string());
    } else {
        let mut set = BTreeSet::new();
        set.insert(value.to_string());
        entries.push((key.to_string(), set));
    }
}

fn set_ordered(entries: &mut Vec<(String, BTreeSet<String>)>, key: &str, values: BTreeSet<String>) {
    if let Some((_, set)) = entries.iter_mut().find(|(k, _)| k == key) {
        *set = values;
    } else {
        entries.push((key.to_string(), values));
    }
}

fn quote_words(values: &BTreeSet<String>) -> String {
    values.iter().cloned().collect::<Vec<_>>().join(" ")
}

pub fn render_completion(shell: &str) -> Result<String, String> {
    if shell != "bash" && shell != "zsh" {
        return Err("Choose bash or zsh.".to_string());
    }

    let mut first: BTreeSet<String> = ["--help", "-h", "--version"]
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let mut direct_flags: BTreeSet<String> = BTreeSet::new();
    let mut second: Vec<(String, BTreeSet<String>)> = Vec::new();
    let mut third: Vec<(String, BTreeSet<String>)> = Vec::new();
    let mut fourth: Vec<(String, BTreeSet<String>)> = Vec::new();
    let mut value_choices: Vec<(String, BTreeSet<String>)> = Vec::new();

    for route in public_command_routes() {
        if route.forms.is_empty() {
            continue;
        }
        for opt in route.options {
            if !opt.hidden {
                if let Some(choices) = opt.completion_choices {
                    let key = if route.prefix.is_empty() {
                        format!("*:{}", opt.name)
                    } else {
                        format!("{}:{}", route.prefix[0], opt.name)
                    };
                    let set: BTreeSet<String> = choices.iter().map(|s| (*s).to_string()).collect();
                    set_ordered(&mut value_choices, &key, set);
                }
            }
        }
        if route.prefix.is_empty() {
            for opt in route.options {
                if !opt.hidden && matches!(opt.name, "--host-mode" | "--surfaces") {
                    direct_flags.insert(opt.name.to_string());
                }
            }
            continue;
        }
        first.insert(route.prefix[0].to_string());
        if route.prefix.len() > 1 {
            add(&mut second, route.prefix[0], route.prefix[1]);
        } else {
            for opt in route.options {
                if !opt.hidden {
                    add(&mut second, route.prefix[0], opt.name);
                }
            }
            for op in route.operands {
                if let OperandType::Choice(choices) | OperandType::TextWithChoices(choices) = op.ty
                {
                    for choice in choices {
                        add(&mut second, route.prefix[0], choice);
                    }
                }
            }
        }
        if route.prefix.len() > 2 {
            let k = format!("{}:{}", route.prefix[0], route.prefix[1]);
            add(&mut third, &k, route.prefix[2]);
        }
        for opt in route.options {
            if opt.hidden {
                continue;
            }
            if let Some(choices) = opt.completion_choices {
                for choice in choices {
                    if route.prefix.len() == 1 {
                        let k = format!("{}:{}", route.prefix[0], opt.name);
                        add(&mut third, &k, choice);
                    } else if route.prefix.len() == 2 {
                        let k = format!("{}:{}:{}", route.prefix[0], route.prefix[1], opt.name);
                        add(&mut fourth, &k, choice);
                    }
                }
            }
        }
        if route.prefix.len() > 1 {
            let k = format!("{}:{}", route.prefix[0], route.prefix[1]);
            for opt in route.options {
                if !opt.hidden {
                    add(&mut third, &k, opt.name);
                }
            }
            for op in route.operands {
                if let OperandType::Choice(choices) | OperandType::TextWithChoices(choices) = op.ty
                {
                    for choice in choices {
                        add(&mut third, &k, choice);
                    }
                }
            }
        }
    }
    for route in public_command_routes() {
        if route.forms.is_empty() || route.prefix.is_empty() {
            continue;
        }
        if !route.prefix[0].starts_with('-') {
            add(&mut second, "help", route.prefix[0]);
        }
    }

    if shell == "bash" {
        let bash_values = value_choices
            .iter()
            .map(|(name, vals)| {
                format!(
                    "    {name}) COMPREPLY=( $(compgen -W '{}' -- \"$current\") ); return ;;",
                    quote_words(vals)
                )
            })
            .collect::<Vec<_>>()
            .join("\n");
        let second_cases = second
            .iter()
            .map(|(k, v)| format!("      {k}) choices='{}' ;;", quote_words(v)))
            .collect::<Vec<_>>()
            .join("\n");
        let third_cases = third
            .iter()
            .map(|(k, v)| format!("      {k}) choices='{}' ;;", quote_words(v)))
            .collect::<Vec<_>>()
            .join("\n");
        let fourth_cases = fourth
            .iter()
            .map(|(k, v)| format!("      {k}) choices='{}' ;;", quote_words(v)))
            .collect::<Vec<_>>()
            .join("\n");
        let direct_fallback = quote_words(&direct_flags);
        return Ok([
            "# Bash completion for pdd".to_string(),
            "_pdd_complete() {".to_string(),
            "  local current=\"${COMP_WORDS[COMP_CWORD]}\" choices".to_string(),
            "  case \"${COMP_WORDS[1]}:${COMP_WORDS[COMP_CWORD-1]}\" in".to_string(),
            bash_values,
            "  esac".to_string(),
            "  case \"$COMP_CWORD\" in".to_string(),
            format!("    1) choices='{}' ;;", quote_words(&first)),
            "    2) case \"${COMP_WORDS[1]}\" in".to_string(),
            second_cases,
            format!("      *) choices='{direct_fallback}' ;;"),
            "    esac ;;".to_string(),
            "    3) case \"${COMP_WORDS[1]}:${COMP_WORDS[2]}\" in".to_string(),
            third_cases,
            format!("      *) choices='{direct_fallback}' ;;"),
            "    esac ;;".to_string(),
            "    4) case \"${COMP_WORDS[1]}:${COMP_WORDS[2]}:${COMP_WORDS[3]}\" in".to_string(),
            fourth_cases,
            format!("      *) choices='{direct_fallback}' ;;"),
            "    esac ;;".to_string(),
            format!("    *) choices='{direct_fallback}' ;;"),
            "  esac".to_string(),
            "  COMPREPLY=( $(compgen -W \"$choices\" -- \"$current\") )".to_string(),
            "}".to_string(),
            "complete -F _pdd_complete pdd".to_string(),
            String::new(),
        ]
        .join("\n"));
    }

    let zsh_values = value_choices
        .iter()
        .map(|(name, vals)| {
            format!(
                "    {name}) choices=({}); _describe \"PDD option\" choices; return ;;",
                quote_words(vals)
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    let second_cases = second
        .iter()
        .map(|(k, v)| format!("      {k}) choices=({}) ;;", quote_words(v)))
        .collect::<Vec<_>>()
        .join("\n");
    let third_cases = third
        .iter()
        .map(|(k, v)| format!("      {k}) choices=({}) ;;", quote_words(v)))
        .collect::<Vec<_>>()
        .join("\n");
    let fourth_cases = fourth
        .iter()
        .map(|(k, v)| format!("      {k}) choices=({}) ;;", quote_words(v)))
        .collect::<Vec<_>>()
        .join("\n");
    let direct_fallback = quote_words(&direct_flags);
    Ok([
        "#compdef pdd".to_string(),
        "_pdd() {".to_string(),
        "  local -a choices".to_string(),
        "  case \"${words[2]}:${words[CURRENT-1]}\" in".to_string(),
        zsh_values,
        "  esac".to_string(),
        "  case $CURRENT in".to_string(),
        format!("    2) choices=({}) ;;", quote_words(&first)),
        "    3) case $words[2] in".to_string(),
        second_cases,
        format!("      *) choices=({direct_fallback}) ;;"),
        "    esac ;;".to_string(),
        "    4) case \"$words[2]:$words[3]\" in".to_string(),
        third_cases,
        format!("      *) choices=({direct_fallback}) ;;"),
        "    esac ;;".to_string(),
        "    5) case \"$words[2]:$words[3]:$words[4]\" in".to_string(),
        fourth_cases,
        format!("      *) choices=({direct_fallback}) ;;"),
        "    esac ;;".to_string(),
        format!("    *) choices=({direct_fallback}) ;;"),
        "  esac".to_string(),
        "  _describe \"PDD command\" choices".to_string(),
        "}".to_string(),
        "compdef _pdd pdd".to_string(),
        String::new(),
    ]
    .join("\n"))
}
