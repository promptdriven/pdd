// The message loop that the prepared copy runs. The dispatch table below it is generated.
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{cell::Cell, io::{BufRead, Write}};

thread_local!(static CALL: Cell<u64> = const { Cell::new(0) });

fn send(frame: Value) {
    let mut out = std::io::stdout().lock();
    writeln!(out, "{frame}").unwrap();
    out.flush().unwrap();
}
fn receive() -> Option<Value> {
    let mut line = String::new();
    (std::io::stdin().lock().read_line(&mut line).unwrap() > 0).then(|| serde_json::from_str(&line).unwrap())
}
pub fn ask(kind: &str, payload: Value) -> Result<Value, String> {
    send(json!({"id": CALL.get(), kind: payload}));
    let mut answer = receive().expect("the host is gone");
    if let Some(code) = answer["error"]["code"].as_str() { return Err(code.into()); }
    Ok(answer[if kind == "invoke" { "invoke_result" } else { "reply" }].take())
}
pub fn sql(text: &str, params: &[Value]) -> Vec<Value> {
    let hash: String = Sha256::digest(text).iter().map(|b| format!("{b:02x}")).collect();
    let statement = format!("sql-{}", &hash[..16]);
    match ask("port", json!({"op": "sql.execute", "args": {"statement": statement, "params": params}})) {
        Ok(Value::Array(rows)) => rows,
        Ok(_) => vec![],
        Err(code) => panic!("{code}"),
    }
}
pub fn serve() {
    while let Some(frame) = receive() {
        let id = frame["id"].as_u64().unwrap();
        CALL.set(id);
        let call = &frame["call"];
        let (prompt, op) = (call["prompt"].as_str().unwrap(), call["op"].as_str().unwrap());
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| dispatch(prompt, op, &call["input"])));
        send(match result {
            Ok(Ok(result)) => json!({"id": id, "result": result}),
            Ok(Err(code)) if ERRORS.contains(&code.as_str()) => json!({"id": id, "error": {"code": code}}),
            _ => json!({"id": id, "error": {"code": "code-error"}}),
        });
    }
}
