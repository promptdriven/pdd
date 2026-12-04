# Run Story tests through a door harness

Write a small harness when `pdd test --target code` needs to call named operations with Story state or simulated ports. Keep the Story's checks in its test JSON. Copy the [Python starter](https://github.com/promptdriven/pdd/blob/main/examples/door/harness.py) or [Node 22.16+ starter](https://github.com/promptdriven/pdd/blob/main/examples/door/harness.mjs) into your repo and wire it to your application dispatcher.

Register the command in the repo's `pdd.json`.

```json
{
  "code": {
    "targets": {
      "prompts/orders.prompt.md": {
        "kind": "door",
        "command": "python3 tests/orders_harness.py"
      }
    }
  }
}
```

The Rust CLI starts one process per scenario from the repo root. The process writes a hello line first, then reads each request and writes one reply on stdout. Write diagnostics to a dedicated local log if you need to inspect them after the run. PDD discards harness stderr. Each frame is one JSON object on one line. Preserve integers exactly, including values larger than JavaScript's safe integer range.

- **Hello** — `{"v":"pdd.door.v1","hello":{"calls":["payment.charge","internal:receipt"]}}`
- **Request** — `{"v":"pdd.door.v1","id":1,"entry_path":"prompts/orders.prompt.md","operation":"add_order","input":{"amount":24},"world":{"orders":[]},"simulation":{}}`
- **Result reply** — `{"id":1,"result":{"order_id":"A1"},"world":{"orders":["A1"]},"calls":["payment.charge"]}`
- **Error reply** — `{"id":1,"error":{"code":"denied","message":"Order denied"},"world":{"orders":[]},"calls":[]}`

List the call names your dispatcher can observe in hello. Use `port.operation` for the current entry, `node.port.operation` for explicit ownership, or `internal:node` for a peer call. Return one name per observed event, including repeats. PDD grades uncalled announced names as zero, including names absent from the current entry’s hosted prompt graph. Announce only the operations your harness can observe. An unknown check is skipped with a reason. An event outside the announced list fails the step.

- Use an in-memory fake store by default. Load the supplied world for each request and return its updated state, even on a domain error. PDD carries that world into the next step.
- To use a database, use a disposable test database. Load the start world and reset or discard the database after each scenario, even if the harness is stopped. On normal completion PDD closes stdin and waits up to 100 ms before killing the process. Keep the live database out of the harness.
- Fake payments, email, other APIs and model calls with saved replies from `simulation`. Record each call in `calls`. Supply clocks, random values and IDs from the test data.
- Send observed results, state and events only. PDD evaluates Story criteria locally.
