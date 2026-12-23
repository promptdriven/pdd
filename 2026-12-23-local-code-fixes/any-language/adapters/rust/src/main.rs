//! Prepares existing Rust to run behind pdd.door.v2. It knows nothing about the shop.
//! Usage: rust-runner plan.json OUT. It writes a copy of the project to OUT, ready for `cargo build`.
//!
//! Rust has no imports to swap while a program runs, so the swap happens in the copy: functions that a
//! prompt or the test database answers keep their signature and types and get a new body.
use quote::{format_ident, quote, ToTokens};
use serde_json::Value;
use std::{fs, path::Path};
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

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let plan: Value = serde_json::from_str(&fs::read_to_string(&args[1]).unwrap()).unwrap();
    let out = Path::new(&args[2]);
    copy(Path::new(plan["root"].as_str().unwrap()), out);
    let modules = plan["modules"].as_object().unwrap();
    let database = &plan["database"];
    let errors = plan["errors"].as_array().unwrap().iter().map(|e| e.as_str().unwrap());

    let mut arms = vec![];
    let mut stack = vec![out.join("src")];
    while let Some(dir) = stack.pop() {
        for entry in fs::read_dir(dir).unwrap().flatten() {
            let path = entry.path();
            if path.is_dir() { stack.push(path); continue; }
            let file = path.strip_prefix(out).unwrap().to_str().unwrap().to_owned();
            let mut source = syn::parse_file(&fs::read_to_string(&path).unwrap()).unwrap();
            let owner = modules.iter().find(|(_, m)| m["file"] == file.as_str());
            let answered = owner.filter(|(prompt, _)| plan["prompts"].as_array().unwrap().iter().any(|p| p == prompt.as_str()));
            let module = format_ident!("{}", path.file_stem().unwrap().to_str().unwrap());
            for item in &mut source.items {
                match item {
                    // Types cross the boundary as JSON, so the copy can read and write them.
                    Item::Struct(s) if s.generics.params.is_empty() => s.attrs.push(parse_quote!(#[derive(serde::Serialize, serde::Deserialize)])),
                    Item::Enum(e) if e.generics.params.is_empty() => e.attrs.push(parse_quote!(#[derive(serde::Serialize, serde::Deserialize)])),
                    Item::Fn(f) => {
                        let op = f.sig.ident.to_string();
                        let names: Vec<_> = params(f).into_iter().map(|p| p.0).collect();
                        if database["file"] == file.as_str() && database["function"] == op.as_str() {
                            let (sql, values) = (&names[0], &names[1]);
                            f.block = parse_quote!({ crate::pdd_door::sql(#sql, #values) });
                        } else if let Some((prompt, m)) = answered.filter(|(_, m)| m["operations"].get(&op).is_some()) {
                            let _ = m;
                            let keys = names.iter().map(|n| n.to_string());
                            let ask = quote!(crate::pdd_door::ask("invoke", serde_json::json!({"prompt": #prompt, "op": #op, "input": {#(#keys: #names),*}})));
                            f.block = if fallible(f) {
                                parse_quote!({ match #ask { Ok(value) => Ok(serde_json::from_value(value).unwrap()), Err(code) => Err(code.into()) } })
                            } else {
                                parse_quote!({ serde_json::from_value(#ask.unwrap()).unwrap() })
                            };
                        } else if let Some((prompt, _)) = owner.filter(|(_, m)| m["operations"].get(&op).is_some()) {
                            let (mut reads, mut passes) = (vec![], vec![]);
                            for (name, ty) in params(f) {
                                let ((ty, by_ref), key) = (owned(&ty), name.to_string());
                                reads.push(quote!(let #name: #ty = serde_json::from_value(input[#key].clone()).map_err(|e| e.to_string())?;));
                                passes.push(if by_ref { quote!(&#name) } else { quote!(#name) });
                            }
                            let ident = &f.sig.ident;
                            let call = quote!(#module::#ident(#(#passes),*));
                            let call = if fallible(f) { quote!(#call.map_err(|e| e.to_string())?) } else { call };
                            arms.push(quote!((#prompt, #op) => { use crate::#module::*; #(#reads)* Ok(serde_json::json!(#call)) }));
                        }
                    }
                    _ => {}
                }
            }
            if file == "src/lib.rs" { source.items.push(parse_quote!(pub mod pdd_door;)); }
            fs::write(&path, source.to_token_stream().to_string()).unwrap();
        }
    }
    let uses = modules.values().map(|m| format_ident!("{}", Path::new(m["file"].as_str().unwrap()).file_stem().unwrap().to_str().unwrap()));
    let dispatch = quote! {
        #[allow(unused_imports)] use crate::{#(#uses),*};
        const ERRORS: &[&str] = &[#(#errors),*];
        fn dispatch(prompt: &str, op: &str, input: &serde_json::Value) -> Result<serde_json::Value, String> {
            match (prompt, op) { #(#arms)* _ => Err("unknown-operation".into()) }
        }
    };
    fs::write(out.join("src/pdd_door.rs"), format!("{}\n{dispatch}", include_str!("door.rs"))).unwrap();
    fs::create_dir_all(out.join("src/bin")).unwrap();
    let name = plan["package"].as_str().unwrap().replace('-', "_");
    fs::write(out.join("src/bin/pdd_door.rs"), format!("fn main() {{ {name}::pdd_door::serve() }}\n")).unwrap();
    let manifest = fs::read_to_string(out.join("Cargo.toml")).unwrap();
    let mut extra = String::new();
    if !manifest.contains("\nserde = ") { extra += "serde = { version = \"1\", features = [\"derive\"] }\n"; }
    if !manifest.contains("\nserde_json = ") { extra += "serde_json = \"1\"\n"; }
    extra += "sha2 = \"0.10\"\n";
    let manifest = manifest.replacen("[dependencies]\n", &format!("[dependencies]\n{extra}"), 1);
    fs::write(out.join("Cargo.toml"), format!("{manifest}\n[workspace]\n")).unwrap();
}
