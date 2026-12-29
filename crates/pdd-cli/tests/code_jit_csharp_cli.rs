use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

const BIN: &str = env!("CARGO_BIN_EXE_pdd");

fn sha256_file(path: &Path) -> String {
    let bytes = fs::read(path).unwrap();
    let digest = Sha256::digest(&bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn find_dotnet_dir() -> Option<PathBuf> {
    let bin_name = if cfg!(windows) {
        "dotnet.exe"
    } else {
        "dotnet"
    };
    if let Some(root) = env::var_os("DOTNET_ROOT").filter(|v| !v.is_empty()) {
        let p = PathBuf::from(root);
        if p.join(bin_name).is_file() {
            return Some(p);
        }
    }
    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            if dir.join(bin_name).is_file() {
                return Some(dir);
            }
        }
    }
    if let Some(home) = env::var_os("HOME").filter(|v| !v.is_empty()) {
        let p = PathBuf::from(home).join(".dotnet");
        if p.join(bin_name).is_file() {
            return Some(p);
        }
    }
    None
}

fn stderr_text(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

#[test]
fn compiled_pdd_binary_runs_csharp_door_v2_adapter_end_to_end() {
    let tmp = tempfile::tempdir().unwrap();
    let repo = tmp.path().join("cs_repo");
    let home = tempfile::tempdir().unwrap();
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(repo.join("user_stories")).unwrap();
    fs::create_dir_all(repo.join("tests")).unwrap();
    fs::create_dir_all(repo.join("Shop")).unwrap();

    let git_init = Command::new("git")
        .current_dir(&repo)
        .args(["init", "-q"])
        .output()
        .unwrap();
    assert!(git_init.status.success(), "git init failed");

    let owner = "prompts/greeter.prompt.md";
    fs::write(
        repo.join(owner),
        "# Greeter\n\nGreets a person using the fixed UTC clock.\n",
    )
    .unwrap();
    fs::write(
        repo.join("Greeter.csproj"),
        r#"<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Library</OutputType>
    <TargetFramework>net8.0</TargetFramework>
    <ImplicitUsings>enable</ImplicitUsings>
    <Nullable>enable</Nullable>
  </PropertyGroup>
</Project>
"#,
    )
    .unwrap();
    fs::write(
        repo.join("Shop/Greeter.cs"),
        r#"// Prompt: prompts/greeter.prompt.md
namespace Shop;

public static class Greeter
{
    public static object Greet(string name, string greeting = "Hello")
    {
        Console.WriteLine("debug log goes to stderr");
        return new
        {
            msg = $"{greeting}, {name}!",
            now = TimeProvider.System.GetUtcNow().ToString("yyyy-MM-ddTHH:mm:ssZ"),
            epoch = DateTimeOffset.UtcNow.ToUnixTimeSeconds(),
        };
    }
}
"#,
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/greeter.md"),
        "# Greeter\n\nAs a user, I want a greeting, so that I verify the C# door adapter.\n\n## Acceptance criteria\n\n1. **greet-default** Greets Ada with default greeting and fixed UTC clock.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/greeter.json"),
        json!({
            "entry_path": owner,
            "steps": [{
                "id": "s1",
                "op": "greet",
                "input": {"name": "Ada"},
                "checks": {
                    "greet-default": [
                        ["result", "/msg", "=", "Hello, Ada!"],
                        ["result", "/now", "=", "2026-06-15T10:30:00Z"],
                        ["result", "/epoch", "=", 1781519400]
                    ]
                }
            }]
        })
        .to_string(),
    )
    .unwrap();

    let csproj_hash = sha256_file(&repo.join("Greeter.csproj"));
    let cs_hash = sha256_file(&repo.join("Shop/Greeter.cs"));
    let dll_rel = pdd_runtime::code_jit::csharp_door_dll_rel_path();

    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (owner): {
                        "kind": "door",
                        "build": [BIN, pdd_runtime::code_jit::DOOR_BUILD_CSHARP_ARG],
                        "start": ["dotnet", dll_rel],
                        "inputs": ["Greeter.csproj", "Shop/Greeter.cs"],
                        "env": ["PATH", "HOME", "DOTNET_ROOT"],
                        "setup": {
                            "modules": {
                                (owner): {
                                    "file": "Shop/Greeter.cs",
                                    "operations": {"greet": ["name", "greeting"]}
                                }
                            },
                            "file_hashes": {
                                "Greeter.csproj": csproj_hash,
                                "Shop/Greeter.cs": cs_hash
                            },
                            "fixed_time": "2026-06-15T10:30:00Z"
                        }
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();

    let base_path = env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".into());
    let dotnet_dir = find_dotnet_dir();
    let full_path = match &dotnet_dir {
        Some(dir) => {
            let mut dirs = vec![dir.clone()];
            dirs.extend(env::split_paths(&base_path));
            env::join_paths(dirs)
                .unwrap()
                .to_string_lossy()
                .into_owned()
        }
        None => base_path,
    };

    let run_cs = |args: &[&str]| {
        let mut cmd = Command::new(BIN);
        cmd.args(args)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", &full_path)
            .env("PDD_RUNTIME_RUNNER_PATH", "/missing");
        if let Some(dir) = &dotnet_dir {
            cmd.env("DOTNET_ROOT", dir);
        }
        cmd.output().unwrap()
    };

    // 1. `pdd test --approve-workspace` builds and runs real C# Story locally with 0 AI calls!
    let test_out = run_cs(&["test", "--approve-workspace"]);
    assert!(
        test_out.status.success(),
        "cs test failed: stdout={} stderr={}",
        String::from_utf8_lossy(&test_out.stdout),
        stderr_text(&test_out)
    );

    // 2. `pdd prompts/greeter.prompt.md --call greet` runs warm local C# code!
    let call_out = run_cs(&[
        owner,
        "--call",
        "greet",
        "--input",
        r#"{"name":"Ada"}"#,
        "--json",
    ]);
    assert!(
        call_out.status.success(),
        "cs call failed: stdout={} stderr={}",
        String::from_utf8_lossy(&call_out.stdout),
        stderr_text(&call_out)
    );
    let v: serde_json::Value = serde_json::from_slice(&call_out.stdout).unwrap();
    assert_eq!(v["ok"], true, "{v}");
    assert_eq!(v["engine"], "local code", "{v}");
    assert_eq!(v["result"]["msg"], "Hello, Ada!", "{v}");
    assert_eq!(v["result"]["now"], "2026-06-15T10:30:00Z", "{v}");
    assert_eq!(v["result"]["epoch"], 1781519400, "{v}");

    // 3. `pdd door check` exercises explicit named parameter override!
    let check_out = run_cs(&[
        "door",
        "check",
        owner,
        "--call",
        "greet",
        "--input",
        r#"{"name":"Grace","greeting":"Hi"}"#,
        "--json",
    ]);
    assert!(
        check_out.status.success(),
        "cs door check failed: stdout={} stderr={}",
        String::from_utf8_lossy(&check_out.stdout),
        stderr_text(&check_out)
    );
    let cv: serde_json::Value = serde_json::from_slice(&check_out.stdout).unwrap();
    assert_eq!(cv["ok"], true, "{cv}");
    assert_eq!(cv["result"]["msg"], "Hi, Grace!", "{cv}");
    assert_eq!(cv["result"]["now"], "2026-06-15T10:30:00Z", "{cv}");
    assert_eq!(cv["result"]["epoch"], 1781519400, "{cv}");
}
