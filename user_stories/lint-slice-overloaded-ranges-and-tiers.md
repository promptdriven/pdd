# Expand Story ranges, count pending Stories in slice-overloaded, and separate Error / Warning / Info tiers

As a developer planning or extending a multi-part product in Prompt Space, I want `pdd lint` to expand Story range syntax (`S01-S18`, `S01–S18`), warn on unparseable `Stories` cells, count only pending Stories in `slice-overloaded`, and separate `Error`, `Warning`, and `Info` diagnostic tiers, so that oversized slices fail before workers spawn, stay quiet once built, and never conflate non-blocking advisories with warnings.

## Acceptance criteria

1. **expand-story-ranges-and-warn-overloaded** When `product/plan.md ## Runs` declares an unsplit slice `R1-server` with `Owns` and `Stories: S01–S18` (en-dash) and zero authored Stories on disk, `plan_slices` expands `stories` to `18` entries (`S01` through `S18`) and emits one non-blocking `slice-overloaded` warning (`severity: "warn"`, `valid: true`) naming `R1-server` and `18` pending Stories.
2. **count-pending-stories-for-built-and-brownfield-slices** When `15` of those `18` Stories (`user_stories/s01-auth.md` through `user_stories/s15-sync.md`) exist on disk in `existing_stories`, `R1-server` has only `3` pending Stories and emits zero `slice-overloaded` warnings; when a Wave 2 brownfield slice `R2-billing` declares `Stories: S19-S26` with zero authored Stories on disk, `plan_slices` emits `slice-overloaded` for `R2-billing` (`8` pending Stories) while keeping `R1-server` quiet.
3. **warn-on-unparseable-stories-cells** When a slice row uses a reversed range (`S18-S01`), a wildcard (`S*`), or multi-word prose (`18 stories`), `plan_slices` emits `slice-stories-unparseable` (`severity: "warn"`, `valid: true`) at that row's line without breaking the valid wave plan.
4. **info-tier-isolated-from-warnings-and-fail-on-warning** When `pdd.json` configures a rule to `"info"`, offline lint formats the finding with `Info:`, places it in `infos` rather than `warnings`, keeps `warnings` empty, and exits `0` under `--fail-on-warning` (`max_warnings: 0`), while `Warning` findings fail `--fail-on-warning` and `Error` findings always exit `1`.

## Rules to check

- `slice-overloaded` and `slice-stories-unparseable` stay non-blocking (`valid: true`, `severity: "warn"`), expand both ASCII hyphen (`-`) and en-dash (`–`) ranges, never false-match `S1` against `user_stories/s10-foo.md`, and run offline with zero AI or network calls.
- `Info` findings must never count toward `--max-warnings` or `--fail-on-warning`.

```pdd-boundary
prompts/cli/slice-plan.prompt.md
prompts/cli/repo-hygiene-lint.prompt.md
prompts/cli/lint-exit-status.prompt.md
```
