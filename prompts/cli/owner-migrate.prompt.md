# Move owners into file comments

Moves prompt owners into file comments and converts older Story tests to named criteria.

An agent sees the owner when it opens a file. Keeping the owner beside the code also lets separate edits move forward without competing for a shared list. Names keep a test attached to the same promise after a Story is reordered.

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
| `main` | `{ argv: text[], stdin?: text }` | `{ exit_code: int, stdout: text, stderr: text }` | — | `repo.list`, `repo.read`, `repo.write`, `story-test-plan.plan` |

## External ports

- `repo.list` — Returns an array of repository-relative paths for the visible Stories, tests and prompts.
- `repo.read` — Takes `{ path }` and returns the file contents or `null` if it is absent.
- `repo.write` — Takes `{ path, content }`. A text value saves the file, and `null` removes the owner list.

## Dependencies

- [File owner lookup](file-owner.prompt.md)
- [Story test plan](story-test-plan.prompt.md)

</details>

## Moving the owner list

Sam runs `pdd migrate` in his checkout. PDD adds `// Prompt: prompts/queue.prompt.md` to `queue.rs`. It adds `# Prompt: prompts/queue.prompt.md` after the shebang in `worker.py`. It lists `settings.json` as `Unowned: settings.json` and removes `pdd-bindings.json`. Later, `pdd owner` finds the owners from the file comments. **The owner list is removed only after all Story groups and owner lines have been saved. Keep the list unchanged if any group fails.**

### `main`

With `argv: []` the maintainer migrates the checkout without network or AI calls. Successful migration exits `0` with empty stderr and prints one `Unowned: <path>` line per skipped file in path order. Each line ends with a newline. The JSON fixture `settings.json` keeps the exact content `{}\n`.

**A file receives one owner line in its own comment style after any required preamble.** For example, `worker.py` becomes `#!/usr/bin/env python3\n# Prompt: prompts/queue.prompt.md\n\nprint("ready")\n`. A CSS file can begin with `/* Prompt: prompts/queue.prompt.md */` and a TOML file with `# Prompt: prompts/queue.prompt.md`. Preserve the file’s newline style, byte-order mark, permissions, and existing content. Required preambles include shebangs, encoding declarations, language directives, build tags, XML declarations, and front matter. Follow the owner line with a blank line. Check that the owner lookup can read it.

Read `modules` entries containing a repository-relative `module` and an optional `prompt` path ending in `.prompt.md`. Repeated entries with the same prompt count once. Leave matching owner lines in place so a retry adds no duplicate. A file with no comment syntax or with binary content stays as it is and appears in the unowned list. An entry with no prompt needs no owner line. If the list is absent, print `No pdd-bindings.json found.\n`. Story conversion still runs when the list is absent.

Invalid arguments or an invalid owner list exit `2` with a single diagnostic line on stderr. Malformed lists print `Invalid owner list: pdd-bindings.json.\n`. Before changing files, reject unsafe paths, symlinks, missing owned targets, and disagreements between two proposed owners or between a proposed owner and an existing owner line. A failure to save a file exits `1` and keeps the owner list. Files already saved have complete owner lines so the migration can resume.

## Giving existing checks a name

**A Story and its companion tests migrate together when their prior criterion links can be resolved.** Skip fixture subprojects. Keep existing names. Recognize numbered and bulleted items under second- or third-level acceptance headings. Preserve a leading UTF-8 byte-order mark, YAML front matter, list markers and line endings. Convert standalone Long v1 tests even when no Short companion exists. Give each unnamed promise a short, unique name from its wording. Preserve the text and order. For example, give the promise `Return red.` the name `return-red`. The Story line becomes `1. **return-red** Return red.`. Resolve old numbers, IDs, and labeled rows through their existing binding. An `AC2` subset keeps its link to the second Story promise. Use its new name for each check and override. Remove `schema_version`, `story_path`, `criteria`, `criteria_scope`, and `check_exemptions` from the scenario. Keep assertion values, step references, seeds, and simulation fixtures intact.

An ambiguous or stale link, a conflicting path, or a conversion that would change behavior exits `2` with the affected file and reason. The affected group stays as it was. Report each broken group on stderr and continue with independent groups. For example, an unresolved Calls target in `tests/broken.json` leaves that group unchanged while `Return red.` still becomes `return-red`. An exemption that hides a gap leaves an uncovered criterion for the maintainer to resolve. A write failure exits `1` and restores the affected Story group. A second run on already converted files makes zero writes.
