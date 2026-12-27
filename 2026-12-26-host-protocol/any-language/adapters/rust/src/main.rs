//! Builds existing Rust to run behind pdd.door.v2. It knows nothing about the shop.
//! The host runs it in the project as the door's `build`, with the setup's path in `PDD_DOOR_SETUP`.
//! The program is then `target/pdd-door/target/debug/pdd_door`.
//!
//! Rust has no imports to swap while a program runs, so the swap happens in a copy: functions that a
//! prompt or the test database answers keep their signature and types and get a new body.
use quote::{format_ident, quote, ToTokens};
use serde_json::Value;
use std::{env, fs, path::Path, process::Command};
use syn::{parse_quote, FnArg, Item, ItemFn, Pat, ReturnType, Type};

fn copy(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap().flatten() {
        let (path, target) = (entry.path(), to.join(entry.file_name()));
        if entry.file_name() == "target" || entry.file_name() == ".git" {
            continue;
        } else if path.is_dir() {
            copy(&path, &target);
        } else {
            fs::copy(path, target).unwrap();
        }
    }
}

fn params(function: &ItemFn) -> Vec<(syn::Ident, Type)> {
    function.sig.inputs.iter().map(|arg| match arg {
        FnArg::Typed(arg) => match &*arg.pat {
            Pat::Ident(name) => (name.ident.clone(), (*arg.ty).clone()),
            _ => panic!("{}: a parameter without a name", function.sig.ident),
        },
        FnArg::Receiver(_) => panic!("{}: methods need an object", function.sig.ident),
    }).collect()
}

fn fallible(function: &ItemFn) -> bool {
    matches!(&function.sig.output, ReturnType::Type(_, ty)
        if ty.to_token_stream().to_string().starts_with("Result"))
}

/// The value to read from JSON for a parameter: `&str` from `String`, `&[T]` from `Vec<T>`, `&T` from `T`.
fn owned(ty: &Type) -> (Type, bool) {
    match ty {
        Type::Reference(r) => match &*r.elem {
            Type::Slice(s) => { let item = &s.elem; (parse_quote!(Vec<#item>), true) }
            Type::Path(p) if p.path.is_ident("str") => (parse_quote!(String), true),
            other => (other.clone(), true),
        },
        other => (other.clone(), false),
    }
}

/// `src/errors.rs#StockError::OutOfStock` is `crate::errors::StockError::OutOfStock`.
fn error_value(name: &Value) -> syn::Expr {
    let (file, value) = name.as_str().unwrap().split_once('#').unwrap();
    let module = file.trim_start_matches("src/").trim_end_matches(".rs").trim_end_matches("/mod").replace('/', "::");
    syn::parse_str(&format!("crate::{module}::{value}")).unwrap()
}

fn main() {
    let setup: Value = serde_json::from_slice(&fs::read(env::var("PDD_DOOR_SETUP").unwrap()).unwrap()).unwrap();
    let out = Path::new("target/pdd-door");
    if out.join("src").exists() { fs::remove_dir_all(out.join("src")).unwrap(); }
    copy(Path::new("."), out);
    let modules = setup["modules"].as_object().unwrap();

    let mut arms = vec![];
    let mut stack = vec![out.join("src")];
    while let Some(dir) = stack.pop() {
        for entry in fs::read_dir(dir).unwrap().flatten() {
            let path = entry.path();
            if path.is_dir() { stack.push(path); continue; }
            let file = path.strip_prefix(out).unwrap().to_str().unwrap().to_owned();
            let mut source = syn::parse_file(&fs::read_to_string(&path).unwrap()).unwrap();
            let owner = modules.iter().find(|(_, m)| m["file"] == file.as_str());
            let answered = owner.filter(|(_, m)| m["swap"].is_object());
            let module = format_ident!("{}", path.file_stem().unwrap().to_str().unwrap());
            // The calls into this module go inside it, where its own imports and types resolve.
            let mut calls = vec![];
            for item in &mut source.items {
                match item {
                    // Types cross the boundary as JSON, so the copy can read and write them.
                    Item::Struct(s) if s.generics.params.is_empty() => s.attrs.push(parse_quote!(#[derive(serde::Serialize, serde::Deserialize)])),
                    Item::Enum(e) if e.generics.params.is_empty() => e.attrs.push(parse_quote!(#[derive(serde::Serialize, serde::Deserialize)])),
                    Item::Fn(f) => {
                        let op = f.sig.ident.to_string();
                        let names: Vec<_> = params(f).into_iter().map(|p| p.0).collect();
                        if let Some(resource) = answered.and_then(|(_, m)| m["swap"]["resource"].as_str()) {
                            let (sql, values) = (&names[0], &names[1]);
                            f.block = parse_quote!({ crate::pdd_door::sql(#resource, #sql, #values) });
                        } else if let Some((prompt, m)) = answered.filter(|(_, m)| m["operations"].get(&op).is_some()) {
                            // The error that existing callers match on. The setup says which value each code means.
                            let failed = m["errors"].as_object().map(|errors| {
                                let arms = errors.iter().map(|(code, name)| { let value = error_value(name); quote!(#code => #value) });
                                quote!(match code.as_str() { #(#arms,)* other => panic!("{other}") })
                            }).unwrap_or(quote!(code.into()));
                            let keys = names.iter().map(|n| n.to_string());
                            let ask = quote!(crate::pdd_door::ask("invoke", serde_json::json!({"prompt": #prompt, "op": #op, "input": {#(#keys: #names),*}})));
                            f.block = if fallible(f) {
                                parse_quote!({ match #ask { Ok(value) => Ok(serde_json::from_value(value).unwrap()), Err(code) => Err(#failed) } })
                            } else {
                                parse_quote!({ serde_json::from_value(#ask.unwrap()).unwrap() })
                            };
                        } else if owner.filter(|(_, m)| m["operations"].get(&op).is_some()).is_some() {
                            let (mut reads, mut passes) = (vec![], vec![]);
                            for (name, ty) in params(f) {
                                let ((ty, by_ref), key) = (owned(&ty), name.to_string());
                                reads.push(quote!(let #name: #ty = serde_json::from_value(input[#key].clone()).map_err(|e| e.to_string())?;));
                                passes.push(if by_ref { quote!(&#name) } else { quote!(#name) });
                            }
                            let ident = &f.sig.ident;
                            let call = quote!(#ident(#(#passes),*));
                            let code = owner.and_then(|(_, m)| m["errors"].as_object()).map(|errors| {
                                let arms = errors.iter().map(|(code, name)| { let value = error_value(name); quote!(#value => #code.to_string()) });
                                quote!(match e { #(#arms,)* _ => "code-error".to_string() })
                            }).unwrap_or(quote!(e.to_string()));
                            let call = if fallible(f) { quote!(#call.map_err(|e| #code)?) } else { call };
                            calls.push(quote!(#op => { #(#reads)* Ok(serde_json::json!(#call)) }));
                        }
                    }
                    _ => {}
                }
            }
            if let Some((prompt, _)) = owner.filter(|_| !calls.is_empty()) {
                source.items.push(parse_quote!(pub fn pdd_call(op: &str, input: &serde_json::Value) -> Result<serde_json::Value, String> {
                    let _ = input;
                    match op { #(#calls)* _ => Err("unknown-operation".into()) }
                }));
                arms.push(quote!(#prompt => crate::#module::pdd_call(op, input)));
            }
            if file == "src/lib.rs" { source.items.push(parse_quote!(pub mod pdd_door;)); }
            fs::write(&path, source.to_token_stream().to_string()).unwrap();
        }
    }
    let dispatch = quote! {
        fn dispatch(prompt: &str, op: &str, input: &serde_json::Value) -> Result<serde_json::Value, String> {
            match prompt { #(#arms,)* _ => Err("unknown-operation".into()) }
        }
    };
    fs::write(out.join("src/pdd_door.rs"), format!("{}\n{dispatch}", include_str!("door.rs"))).unwrap();
    fs::create_dir_all(out.join("src/bin")).unwrap();
    let manifest = fs::read_to_string(out.join("Cargo.toml")).unwrap();
    let name = manifest.split("name = \"").nth(1).unwrap().split('"').next().unwrap().replace('-', "_");
    fs::write(out.join("src/bin/pdd_door.rs"), format!("fn main() {{ {name}::pdd_door::serve() }}\n")).unwrap();
    let mut extra = String::new();
    if !manifest.contains("\nserde = ") { extra += "serde = { version = \"1\", features = [\"derive\"] }\n"; }
    if !manifest.contains("\nserde_json = ") { extra += "serde_json = \"1\"\n"; }
    let manifest = manifest.replacen("[dependencies]\n", &format!("[dependencies]\n{extra}"), 1);
    fs::write(out.join("Cargo.toml"), format!("{manifest}\n[workspace]\n")).unwrap();
    let built = Command::new("cargo").args(["build", "-q", "--bin", "pdd_door"]).current_dir(out).env("RUSTFLAGS", "-Awarnings").status();
    assert!(built.unwrap().success());
}
