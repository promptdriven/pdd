// Prompt: prompts/cli/formal-verify.prompt.md

use super::*;

fn class_name(file: &str, code: &str) -> Option<String> {
    static PACKAGE: OnceLock<Regex> = OnceLock::new();
    static CLASS: OnceLock<Regex> = OnceLock::new();
    let (stem, ext) = file.rsplit('/').next()?.rsplit_once('.')?;
    if !matches!(ext, "java" | "kt") {
        return None;
    }
    let class = CLASS
        .get_or_init(|| Regex::new(r"\b(?:class|interface|enum|record|object)\s+(\w+)").unwrap());
    if !class.captures_iter(code).any(|cap| &cap[1] == stem) {
        return None;
    }
    let package =
        PACKAGE.get_or_init(|| Regex::new(r"(?m)^\s*package\s+([\w.]+)\s*(?:;|$)").unwrap());
    Some(match package.captures(code) {
        Some(cap) => format!("{}.{}", &cap[1], stem),
        None => stem.to_string(),
    })
}

pub(in crate::formal) fn jvm_source_class(root: &Path, file: &str) -> Option<String> {
    if !file.ends_with(".java") && !file.ends_with(".kt") {
        return None;
    }
    let source = read_safe_utf8(root, file, DEFAULT_MAX_FILE_BYTES)?;
    class_name(file, &lex_c_style_source(&source, false, false).code_only)
}

pub(in crate::formal) fn resolve_jvm_production_imports(
    root: &Path,
    file: &str,
    lexed: &LexedSource,
    repo_files: &[String],
) -> Vec<String> {
    static IMPORT: OnceLock<Regex> = OnceLock::new();
    let imports = IMPORT
        .get_or_init(|| Regex::new(r"(?m)^\s*import\s+(?:static\s+)?([\w.]+)\s*(?:;|$)").unwrap());
    let Some(test_class) = class_name(file, &lexed.code_only) else {
        return Vec::new();
    };
    let package = |class: &str| {
        class
            .rsplit_once('.')
            .map_or("", |(pkg, _)| pkg)
            .to_string()
    };
    let test_package = package(&test_class);
    let imported: Vec<_> = imports
        .captures_iter(&lexed.code_only)
        .map(|cap| cap.get(1).unwrap().as_str())
        .collect();
    let code = imports.replace_all(&lexed.code_only, "");
    let Some((project, _)) = file.split_once("src/test/") else {
        return Vec::new();
    };
    let production_dir = format!("{project}src/main/");
    repo_files
        .iter()
        .filter(|path| {
            if !is_production_code_file(path) || !path.starts_with(&production_dir) {
                return false;
            }
            let Some(class) = jvm_source_class(root, path) else {
                return false;
            };
            let symbol = class.rsplit('.').next().unwrap_or(&class);
            let escaped = regex::escape(symbol);
            let usage = Regex::new(&format!(r"\b{escaped}\s*(?:\(|\.\s*\w+\s*\()")).unwrap();
            let shadow = Regex::new(&format!(r"\b(?:class|interface|enum|record|object|typealias|val|var)\s+{escaped}\b|\b{escaped}\s*(?:=|:)|\b[\w.>\]]+\s+{escaped}\s*[,);]")).unwrap();
            let unqualified = usage.find_iter(&code).any(|found| {
                !code[..found.start()].trim_end().ends_with('.')
            });
            if !unqualified || shadow.is_match(&code) {
                return false;
            }
            let mut explicit = imported.iter().filter(|name| name.rsplit('.').next() == Some(symbol));
            match (explicit.next(), explicit.next()) {
                (Some(name), None) => *name == class,
                (None, _) => package(&class) == test_package,
                _ => false,
            }
        })
        .cloned()
        .collect()
}
