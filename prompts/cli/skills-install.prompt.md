# Global PDD skill installation and automatic sync

Installs and atomically updates the bundled `/pdd` and `/autopilot` skills in user-global agent folders, removes retired PDD split skills, respects Claude Code plugin installs, syncs once per CLI version, and reports skill drift read-only.

Coding agents read skills from user-level folders that also hold a person's own custom skills and developer Git checkouts. Overwriting an unmarked skill, downgrading a newer version, or copying skills into a project repository would destroy user work or pollute Git diffs.

**In short**
- Starts when `pdd setup`, `pdd update`, `pdd doctor`, `pdd --version`, or once-per-version auto-sync runs.
- Limits: 2 bundled skills (`pdd`, `autopilot`), 10 retired split skill names, user-global roots only, never touches repositories or non-PDD folders.
- When it says no: filesystem failures return `io_error`, and once-per-version sync refuses to stamp the version marker while any error or stranded retired skill remains.

![Inputs, outputs and dependencies of cli/skills-install](../../.pdd/cards/cli/skills-install.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `has_claude_plugin_install` | `{ home: text, claude_config_dir? }` | `{ installed: bool, path?: text }` | — | `fs.read` |
| `setup_skills` | `{ package_root?, cwd, home, claude_config_dir?, codex_home?, skills_dir?, env }` | `{ results: SkillRoot[] }` | `io_error` | `fs.read`, `fs.write` |
| `sync_owned_user_skills` | `{ package_root?, home, claude_config_dir?, codex_home?, state_root?, env, force: bool }` | `{ updated: text[], warnings: text[] }` | — | `fs.read`, `fs.write` |
| `find_skills` | `{ package_root?, cwd, home, claude_config_dir?, codex_home? }` | `{ results: SkillRoot[] }` | — | `fs.read` |

## Shared state

- `skill_roots` — `r/w` — [SkillRoot](../../contracts/setup.md#skillroot)

## External ports

- `fs.read`
- `fs.write`

## Dependencies

- [SkillRoot](../../contracts/setup.md#skillroot)
- [InstallState](../../contracts/setup.md#installstate)

</details>

## One skill setup from start to finish

Jonah upgrades `pdd` to `0.9.0` and runs `pdd setup`. The installer checks his Claude plugins folder and sees no PDD plugin installed. It inspects `~/.agents/skills`, `~/.claude/skills`, and `~/.gemini/skills`, finds PDD-managed `0.8.0` copies marked with `.pdd-skill.json`, and leaves Jonah's personal `deploy/` skill untouched. It swaps in the bundled `0.9.0` copies of `pdd` and `autopilot` through sibling temp directories and removes an old PDD-managed `pdd-check/` folder. Jonah's repository folder is never touched. **PDD only writes to folders it clearly owns and never copies skills into a repository.**

## Ownership and target rules

Bundled skills are the 2 visible skills `pdd` and `autopilot`, each carrying `pdd-skills: VERSION` in its `SKILL.md` frontmatter. The 10 retired split skill names are `pdd-autopilot`, `pdd-check`, `pdd-merge`, `pdd-setup`, `pdd-prompting`, `pdd-small-change`, `pdd-bug`, `pdd-feature`, `pdd-product`, and `pdd-graph`.

The `/pdd` bundle includes `SKILL.md` and every canonical guide in `skills/pdd/references/`. Installed copies preserve the paths and bytes of the source files, including the on-demand `ports-and-native.md` and `story-harnesses.md` guides.

The repository checks these limits in CI. `SKILL.md` fits in `6,144` bytes. The core guides `prompting.md` and `stories.md` each fit in `8,192` bytes. Every other Markdown reference fits in `15,360` bytes.

**A folder is PDD-managed only when it is a real non-symlink directory with no `.git` inside and holds either a regular `.pdd-skill.json` (`{"package":"pdd","version","digest"}`) or a regular `SKILL.md` with `pdd-skills: <version>` frontmatter.**

Version checks use full SemVer precedence where prereleases sort below releases, and `pdd-skills:` frontmatter values must be strict SemVer scalars (optional matching quotes and trailing `#` comment only; values with trailing garbage are ignored). Older or same-version differing PDD-managed copies are replaced atomically via a sibling temporary directory and swap. Newer SemVer copies are never downgraded, unmarked user folders are never modified, and symlinks or developer Git checkouts are never overwritten. Whenever a PDD-managed skill folder carries a strictly newer SemVer than the running CLI — inspecting both `.pdd-skill.json` and `SKILL.md` `pdd-skills:` frontmatter and using the newer SemVer so an older marker never masks newer frontmatter — PDD keeps the newer copy untouched and emits a deduplicated version-skew warning naming both versions and instructing the user to run `pdd update`. Equal or older installed skill versions do not trigger the CLI-older skew warning.

Retired cleanup removes real PDD-managed retired folders and unlinks (without following targets) retired symlinks only when they do not point into a Git checkout and are either broken or point to a PDD-managed folder in another known user agent skill root.

For example: if `~/.agents/skills/pdd` is at `0.9.0-rc.1` and bundled `pdd` is `0.9.0`, the release replaces the prerelease; if `~/.agents/skills/pdd` is a symlink to `~/dev/pdd/skills/pdd`, it is left untouched.

## Checking plugins and syncing roots

### `has_claude_plugin_install`

Reads `<claudeBase>/plugins/installed_plugins.json` (using `claude_config_dir` when set, else `~/.claude`) and reports whether a PDD plugin (`pdd` or `promptdriven/pdd`) is registered.

**When Claude's plugin registry owns PDD, bundled skills are not copied a second time into Claude's skills folder.**

Returns `{ installed: true, path }` when found, or `{ installed: false }` otherwise.

For example: when `~/.claude/plugins/installed_plugins.json` lists `promptdriven/pdd`, `has_claude_plugin_install` returns `installed: true` and `setup_skills` marks that root `plugin_managed: true` while still cleaning removable retired split skills.

### `setup_skills`

Installs missing bundled skills, upgrades stale PDD-managed copies, and cleans removable retired split skills across user-global roots, returning `{ results }` of [SkillRoot](../../contracts/setup.md#skillroot) entries.

**Each global skill root is evaluated on its own, independent of any project-local skill folder, and `setup_skills` never runs repository initialization.**

Default global roots are:

- `~/.agents/skills` (open standard and Codex).
- `~/.claude/skills`, or absolute `$CLAUDE_CONFIG_DIR/skills`, only when Claude Code is detected (`claude` on `PATH`, existing `~/.claude.json` or `$CLAUDE_CONFIG_DIR/.claude.json`, existing `<claudeBase>/settings.json`, or `<claudeBase>/plugins`) or when that skills folder already holds PDD-managed or retired skills (skipping bundled copies when `plugin_managed` is `true`, while still cleaning retired skills; never creating `~/.claude/skills` when Claude Code is absent).
- `~/.gemini/skills` and `~/.gemini/config/skills` when Antigravity is detected or either folder already holds PDD or retired skills.
- Existing PDD-managed secondary Codex roots (`~/.codex/skills`, `$CODEX_HOME/skills`) refreshed only if already present, never created from scratch.

When explicit `skills_dir` (`--skills-dir PATH`) is passed, `setup_skills` targets only that folder. Any PDD-managed skill whose installed version is strictly newer than the running CLI is recorded on its root result so `pdd setup` prints a deduplicated version-skew warning naming both versions and `pdd update` without modifying that skill folder. Any disk read or write failure says no → `io_error`.

For example: running `pdd setup --skills-dir /tmp/custom-skills` writes `pdd` and `autopilot` only into `/tmp/custom-skills` and skips `~/.agents/skills` and `~/.claude/skills`.

### `sync_owned_user_skills`

Runs automatic once-per-version synchronization of PDD-managed user skill folders and returns `{ updated, warnings }`.

**Auto-sync saves `<state_root>/skills-sync.json` (`{"version": VERSION}`) only after a clean pass with zero errors and zero stranded retired skills.**

When `force` is `false` and the cached SemVer in `skills-sync.json` is greater than or equal to the current CLI version, auto-sync skips copying and never downgrades `skills-sync.json`, while still scanning PDD-managed user skill folders read-only to return deduplicated version-skew warnings naming both versions and `pdd update` whenever any installed skill has a strictly newer SemVer than the current CLI version.

For example: if `skills-sync.json` already holds `"0.9.0"` and `force` is `false`, `pdd` `0.9.0` skips writes with `updated: []` and returns `warnings: []` when skills match `0.9.0`, yet still returns a `pdd update` warning if a `1.0.0` skill is later installed under `~/.claude/skills/pdd`; running `0.8.9` likewise keeps `"0.9.0"` untouched and warns with `pdd update`.

### `find_skills`

Scans project-local and deduplicated user skill folders read-only and returns `{ results }` reporting `scope`, `root`, `found`, `stale`, `stale_skills`, and `retired_skills`.

**Discovery performs zero disk writes and reports stranded retired split skills even when no `pdd/` directory exists.**

This feeds honest drift reporting into `pdd --version` and `pdd doctor`.

For example: if `~/.agents/skills` has no `pdd/` folder yet still contains a PDD-managed `pdd-bug/` folder, `find_skills` reports `pdd-bug` under `retired_skills` without deleting it.
