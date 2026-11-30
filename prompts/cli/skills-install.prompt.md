# Global PDD skill installation and automatic sync

Install, upgrade, retire, and discover global user PDD skills across agent directories without touching custom skills or project-local folders. Keep installs idempotent, Claude plugin-aware, and automatically synced once per CLI version.

## Dependencies

- Read the full [Prompting guide](../../skills/pdd/references/prompting.md) before changing this prompt.
- Follow the [public boundary](public-boundary.prompt.md).

## Domain decisions

### Shipped, retired, and PDD-managed recognition

- `PDD_SKILL_NAMES`: `['pdd']` (the single `/pdd` router skill).
- `RETIRED_SKILL_NAMES`: `['pdd-autopilot', 'pdd-check', 'pdd-merge', 'pdd-setup', 'pdd-prompting', 'pdd-small-change', 'pdd-bug', 'pdd-feature', 'pdd-product', 'pdd-graph']`.
- **PDD-managed dir:** real directory (not symlink or regular file), no `.git`, containing either a regular `.pdd-skill.json` (any content, including invalid JSON) or a regular non-symlink `SKILL.md` with YAML frontmatter `pdd-skills: <version>` (non-null `skillVersion(dir)`, LF and CRLF).
- **Marker & atomic swap:** `.pdd-skill.json` stores `{"package":"pdd","version","digest"}` (`digest` = SHA-256 of sorted relative paths and bytes). Copy to temp sibling dir, write marker, move old dir to backup, rename atomically, and remove backup (best-effort rollback on failure).

| Entry | Rule |
|---|---|
| `PDD_SKILL_NAMES` managed dir | Replace when version is older, same-version digest differs, or `.pdd-skill.json` is invalid JSON, writing a `.pdd-skill.json`-marked copy. Never downgrade newer versions. |
| `RETIRED_SKILL_NAMES` managed dir | Remove any real PDD-managed directory (without `.git`). |
| `RETIRED_SKILL_NAMES` symlink | Unlink via `unlinkSync` (never following/deleting targets) only if not pointing into a git checkout (any ancestor below `$HOME` with `.git`, checked via `readlinkSync` for live and dangling targets) and either dangling (`ENOENT`/`ENOTDIR`) or pointing to a live PDD-managed dir in another known user agent skill dir (e.g. `~/.claude/skills/pdd-bug -> ../../.agents/skills/pdd-bug` from `npx skills add`). |
| Protected entries | Never touch non-PDD skills (`finish-pr`, `cot-review`), unmarked folders lacking both `.pdd-skill.json` and `pdd-skills:`, symlinks outside user agent skill roots or into git checkouts, regular files, or project-local skill folders. |

### Global targets and Claude plugin handling

```mermaid
flowchart TD
  A["Select global roots"] --> B{"Claude plugin installed?"}
  B -- "Yes" --> C["Skip active copy; prune retired"]
  B -- "No" --> D["Sync active and prune retired"]
```

| Target | Root | Rule |
|---|---|---|
| `Codex` | `<home>/.agents/skills` | Default (open agentskills.io standard: Codex, Gemini, Cursor, etc.) |
| `Claude` | `<claudeConfigDir>/skills` if absolute, else `<home>/.claude/skills` | Default; plugin-aware |
| `Antigravity` | `<home>/.gemini/config/skills` | Only if `<home>/.gemini/antigravity-cli`, `<home>/.gemini/config/mcp_config.json`, `agy` on `PATH`, or existing PDD-managed/removable retired skills exist there |
| `Custom` (`agent: 'Custom'`) | `[resolve(cwd, skillsDir)]` | Exclusive target when `skillsDir` is provided |

- **Project isolation:** never skip global setup because `cwd` has project skills; read only each target's global root, never `<cwd>/.agents/skills` or `<cwd>/.claude/skills`.
- **Secondary Codex roots:** refresh existing PDD-managed `<home>/.codex/skills` and absolute `<codexHome>/skills` without creating absent ones.
- **Claude plugin detection (`hasClaudePluginInstall`):** inspect `<claudeBase>/plugins/installed_plugins.json` (`<claudeConfigDir>` if absolute, else `<home>/.claude`) matching strictly `/^pdd(?:@|$)|^promptdriven\/pdd(?:@|$)/i` (never arbitrary plugins in a `pdd` marketplace).
- **Plugin-managed Claude cleanup:** in `setupSkills` and `syncOwnedUserSkills`, still remove removable `RETIRED_SKILL_NAMES` dirs and retired agent-root/dangling symlinks, leaving custom dirs, external/git symlinks, and any existing `pdd` copy untouched.
- **Plugin-managed Claude skip:** skip copying or syncing `PDD_SKILL_NAMES` to avoid duplicate `/pdd` entries (`setupSkills` returns `{ agent: 'Claude', root, found: pluginPath, pluginManaged: true, removed, ... }`).

### Once-per-version sync and read-only discovery

- **Sync cache (`syncOwnedUserSkills`):** store `{"version": VERSION}` at `<stateRoot>/skills-sync.json` (`stateRoot` defaults to `resolvePddStateBase(env)` or `{ HOME: home }` when `env` is absent). If `force` is falsy and version matches, return `{ updated: [] }` with zero scans.
- **Sync roots:** scan deduplicated user roots (`<home>/.agents/skills`, secondary Codex roots, Claude's root, `<home>/.gemini/config/skills`) with `setupSkills` rules, reporting errors via `onError`.
- **Sync stamp invariant:** never stamp `skills-sync.json` if any error occurred or stranded retired PDD skills remain. When zero managed roots and zero retired skills remain, write zero skill folders, record `skills-sync.json` (fail-open), and return `{ updated: [] }`.
- **Read-only discovery (`findSkills`):** zero writes; checks `PDD_SKILL_NAMES` and `RETIRED_SKILL_NAMES` across canonicalized, deduplicated project and user roots, returning rows with `scope` (`'project' | 'user'`), `root`, `found`, `stale`, `staleSkills`, and `retiredSkills` (`[{ name, kind: 'dir' | 'symlink', version }]`).
- **Stranded retired warning:** surface stranded retired PDD skills (`.pdd-skill.json`, `pdd-skills:` frontmatter, or retired agent-root/dangling symlinks) even when `pdd/` is missing (`found: null, root: folder, retiredSkills: [...]`) so `pdd --version` warns loudly.

## Operations

Module: `src/shared/skills-install.mjs` (re-exported via `src/skills-install.mjs`).

| Operation | Input | Output | Errors |
|---|---|---|---|
| `PDD_SKILL_NAMES`, `RETIRED_SKILL_NAMES` | — | `string[]` constants | None |
| `hasClaudePluginInstall` | `{ home, claudeConfigDir }` | Plugin match or falsy | None |
| `setupSkills` | `{ packageRoot, cwd, home, claudeConfigDir, codexHome, skillsDir, env }` | Target install rows | Filesystem errors |
| `syncOwnedUserSkills` | `{ packageRoot, home, claudeConfigDir, codexHome, stateRoot, env, force, onError }` | `{ updated }` | Routed to `onError` |
| `findSkills` | `{ packageRoot, cwd, home, claudeConfigDir, codexHome }` | Discovery rows | None |
