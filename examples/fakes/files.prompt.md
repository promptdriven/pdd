# Note reader

Reads one UTF-8 text note from a supplied file reader by its exact POSIX path.

A note check must never touch files on the host disk or silently alter line endings. Otherwise tests depend on whatever happens to sit on a developer's machine and lose exact formatting.

**In short**
- Starts when a caller asks to read a note at an exact POSIX path.
- Limits: 1 read call per request, for existing regular UTF-8 files only.
- When it fails: if the path is missing or not a regular file, the file reader cannot return a note and nothing on the host disk is touched.

![Inputs, outputs and dependencies of fakes/files](files.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Calls |
|---|---|---|---|
| `readNote` | `{ path: text }` | `{ content: text }` | `files.read` |

Module file: `files.mjs` exports `readNote(files, path)`.

## External ports

- `files.read` takes `{ path: text }` and returns `{ content: text }`.

</details>

## Sam reads one note

Sam keeps short notes in a seeded folder for her test run. The folder has one regular UTF-8 file at `/notes/hello.txt` holding `Hello` followed by one newline. She asks for `/notes/hello.txt` through the supplied file reader. The reader fetches that exact path once and hands back `Hello\n` unchanged.

## Reading a note

### `readNote`

A caller asks for the text of a single note by `path`. The operation calls `files.read` once with `{ path }` and returns `{ content }` exactly as received.

**Paths match existing regular UTF-8 files by exact POSIX path, and the returned text is never trimmed or changed.** Line endings and whitespace stay verbatim, and the module never touches the host disk directly.

For example: when `/notes/hello.txt` holds `Hello\n`, calling `readNote` with `{ path: "/notes/hello.txt" }` reads that path once and returns `{ content: "Hello\n" }`.
