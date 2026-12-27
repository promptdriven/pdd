// The message loop that the prepared copy runs. The dispatch table below it is generated.
use serde_json::{json, Map, Value};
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
    let id = CALL.get();
    send(json!({"id": id, kind: payload}));
    let mut answer = loop {
        let frame = receive().expect("the host is gone");
        if frame.get("call").is_none() { break frame; }
        serve_call(&frame); // A call that arrives while this program waits for a prompt.
        CALL.set(id);
    };
    if let Some(code) = answer["error"]["code"].as_str() { return Err(code.into()); }
    Ok(answer[if kind == "invoke" { "invoke_result" } else { "reply" }].take())
}
pub fn sql(resource: &str, text: &str, params: &[Value]) -> Vec<Value> {
    let got = ask("port", json!({"op": "sql.local_query", "args": {"resource": resource, "sql": text, "params": params}})).unwrap();
    let names: Vec<String> = serde_json::from_value(got["columns"].clone()).unwrap();
    let row = |row: &Value| names.iter().cloned().zip(row.as_array().unwrap().iter().cloned()).collect::<Map<_, _>>().into();
    got["rows"].as_array().unwrap().iter().map(row).collect()
}
fn serve_call(frame: &Value) {
    let (id, call) = (frame["id"].as_u64().unwrap(), &frame["call"]);
    CALL.set(id);
    let (prompt, op) = (call["prompt"].as_str().unwrap(), call["op"].as_str().unwrap());
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| dispatch(prompt, op, &call["input"])));
    send(match result {
        Ok(Ok(result)) => json!({"id": id, "result": result}),
        Ok(Err(code)) if code.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_') => json!({"id": id, "error": {"code": code}}),
        _ => json!({"id": id, "error": {"code": "code-error"}}),
    });
}
pub fn serve() {
    assert!(receive().is_some_and(|frame| frame.get("setup").is_some())); // The build has already used it.
    send(json!({"v": "pdd.door.v2", "setup_ok": true}));
    while let Some(frame) = receive() { serve_call(&frame); }
}
