# Door starter harnesses

Own `examples/door/harness.py` and `examples/door/harness.mjs` as language variants of the same examples. Provide reusable protocol plumbing for a repository-authored dispatcher. The Python starter uses native arbitrary-precision integers. The Node starter uses the JSON reviver's original integer source and raw JSON serialization so large signed integers round trip as BigInt.

## Domain decisions

- Expose `serve(dispatch, names)` in Python and Node. Announce the supplied iterable of names in a `pdd.door.v1` hello line. Read and reply with one JSON object per line on stdio. A dispatcher takes `entry_path, operation, input, world, simulation` and returns an object containing `world`, `calls` and exactly one of `result` or `error`. The Node dispatcher may be async. Include the request's ID in the reply and flush output. Propagate setup and unexpected application exceptions out of the harness so the driver reports a broken exchange.
- Expose `saved_reply` in Python and `savedReply` in Node, taking `simulation, calls, name, args` with an empty object as the default arguments. Look up a `fixture.lookup` case, counting calls in the supplied per-step list starting at 1. Record each attempted event. Pick the first case whose optional args exactly match and whose optional call index matches, returning its saved result. Missing bindings, unsupported actions and unmatched cases raise errors. The caller may implement additional port types over world data.
- Keep checks and assertions out of the harness. The repository chooses code entry points and controls all outside effects with the supplied data.
