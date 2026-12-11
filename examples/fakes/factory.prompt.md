# Personal greeter

Creates individual greeters that each remember their own opening phrase and place it right in front of any person's name.

Each greeter must keep its own phrase separate from every other greeter and preserve exact spacing. If one greeter overwrites another or strips a trailing space, greetings run words together or greet people with the wrong phrase.

**In short**
- Starts when a caller makes a new greeter with a prefix, or asks an existing greeter to greet someone by name.
- Limits: 1 saved prefix per greeter handle, loaded 1 time per greeting with 0 text changes.
- When it fails: if a caller invents a fake handle instead of using the one given back at creation, no saved prefix exists for it.

![Inputs, outputs and dependencies of fakes/factory](factory.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Calls |
|---|---|---|---|
| `createGreeter` | `{ prefix: text }` | `{ handle: text }` | `instances.store` |
| `greet` | `{ handle: text, name: text }` | `{ text: text }` | `instances.load` |

Module file: `factory.mjs` exports `createGreeter(prefix)`, which returns an object with `greet(name)`. The `instances` ports represent that closure state during Prompt Interpreter runs rather than an extra JavaScript argument.

## External ports

- `instances.store` takes `{ handle: text, config: { prefix: text } }` and returns `{ config: { prefix: text } }`.
- `instances.load` takes `{ handle: text }` and returns `{ config: { prefix: text } }`.

</details>

## Maya greets Ada

Maya wants a friendly greeter for her welcome desk. She creates a greeter with the prefix `Hello `, keeping the space at the end. She receives an opaque handle that points to that greeter. Later, Ada arrives at the desk. Maya passes the handle and `Ada` to the greeter, and it answers `Hello Ada`.

## Making and using a greeter

### `createGreeter`

A caller creates a new greeter that captures its own `prefix`. The operation saves `{ handle, config: { prefix } }` through `instances.store` using the opaque `handle` issued by the executor, and returns `{ handle }`.

**Handles are opaque and must never be invented by callers or operations.** The saved `prefix` stays exact, including leading or trailing spaces.

For example: creating a greeter with `{ prefix: "Hello " }` saves `{ config: { prefix: "Hello " } }` under the issued handle and returns that `{ handle }`.

### `greet`

A caller asks an existing greeter to greet `name` using its `handle`. The operation loads `{ config: { prefix } }` once through `instances.load` with `{ handle }` and returns `{ text }` formed by joining `prefix` directly before `name`.

**Neither the saved prefix nor the supplied name is trimmed or altered.** Each greeter reads only its own handle's prefix.

For example: using the handle created with `Hello ` and passing `name` as `Ada` returns `{ text: "Hello Ada" }`.
