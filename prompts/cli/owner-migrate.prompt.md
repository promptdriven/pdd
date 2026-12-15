# Move owners into file comments

Moves prompt owners from a repository’s owner list into the files they own.

An agent sees the owner when it opens a file. Keeping the owner beside the code also lets separate edits move forward without competing for a shared list.

**In short**
- Starts when a maintainer runs `pdd migrate` anywhere in the repository.
- Reads a `pdd.bindings.v1` list of up to 1 MiB and keeps each owner line inside the first 4 KiB.
- Reports files that will be unowned. A failed migration keeps the list so the maintainer can fix the issue and retry.

![Inputs, outputs and dependencies of cli/owner-migrate](../../.pdd/cards/cli/owner-migrate.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Commands

Entry: `main({ argv, stdin? })`

| Command | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `main` | `{ argv: text[], stdin?: text }` | `{ exit_code: int, stdout: text, stderr: text }` | — | `repo.read`, `repo.write` |

## External ports

- `repo.read` — Takes `{ path }` and returns the file contents or `null` if it is absent.
- `repo.write` — Takes `{ path, content }`. A text value saves the file, and `null` removes the owner list.

## Dependencies

- [File owner lookup](file-owner.prompt.md)

</details>

## Moving the owner list

Sam runs `pdd migrate` in his checkout. PDD adds `// Prompt: prompts/queue.prompt.md` to `queue.rs`. It adds `# Prompt: prompts/queue.prompt.md` after the shebang in `worker.py`. It lists `settings.json` as `Unowned: settings.json` and removes `pdd-bindings.json`. Later, `pdd owner` finds the owners from the file comments. **The owner list is removed only after all owner lines have been saved.**

### `main`

With `argv: []` the maintainer migrates the checkout without network or AI calls. Successful migration exits `0` with empty stderr and prints one `Unowned: <path>` line per skipped file in path order. Each line ends with a newline. The JSON fixture `settings.json` keeps the exact content `{}\n`.

**A file receives one owner line in its own comment style after any required preamble.** For example, `worker.py` becomes `#!/usr/bin/env python3\n# Prompt: prompts/queue.prompt.md\n\nprint("ready")\n`. A CSS file can begin with `/* Prompt: prompts/queue.prompt.md */` and a TOML file with `# Prompt: prompts/queue.prompt.md`. Preserve the file’s newline style, byte-order mark, permissions, and existing content. Required preambles include shebangs, encoding declarations, language directives, build tags, XML declarations, and front matter. Follow the owner line with a blank line. Check that the owner lookup can read it.

Read `modules` entries containing a repository-relative `module` and an optional `prompt` path ending in `.prompt.md`. Repeated entries with the same prompt count once. Leave matching owner lines in place so a retry adds no duplicate. A file with no comment syntax or with binary content stays as it is and appears in the unowned list. An entry with no prompt needs no owner line. If the list is absent, print `No pdd-bindings.json found.\n`, exit `0`, and make no writes.

Invalid arguments or an invalid owner list exit `2` with a single diagnostic line on stderr. Malformed lists print `Invalid owner list: pdd-bindings.json.\n`. Before changing files, reject unsafe paths, symlinks, missing owned targets, and disagreements between two proposed owners or between a proposed owner and an existing owner line. A failure to save a file exits `1` and keeps the owner list. Files already saved have complete owner lines so the migration can resume.
