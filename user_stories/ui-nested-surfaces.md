# Isolate nested UI surfaces without hiding real connectivity defects

As a repository maintainer hosting multiple UI surfaces under a shared directory such as `prompts/v2/`, I want offline connectivity lint to check each nested surface independently while still catching unreachable or dead-end screens, so that independent surfaces never trigger false cross-surface warnings.

## Acceptance criteria

1. **nested-home-surfaces-pass** When `prompts/v2/workspace/home.prompt.md` and `prompts/v2/visitor/home.prompt.md` are standalone screens under `prompts/v2/` with zero cross-links, `check_ui_screen_connectivity` splits them into `prompts/v2/visitor` and `prompts/v2/workspace` and returns zero findings.
2. **nested-multi-entry-isolates-and-catches-orphan** When `prompts/v2/workspace/canvas.prompt.md` links two-way with `prompts/v2/workspace/detail.prompt.md`, `prompts/v2/workspace/orphan.prompt.md` is unlinked, `prompts/v2/visitor/lobby.prompt.md` is standalone, and `entry_paths` lists both `prompts/v2/workspace/canvas.prompt.md` and `prompts/v2/visitor/lobby.prompt.md`, `check_ui_screen_connectivity` checks each nested surface separately, emits zero findings on `prompts/v2/visitor`, and emits one `ui-unreachable-screen` warning on `prompts/v2/workspace/orphan.prompt.md` at line `5`.
3. **explicit-surface-roots-isolate-surfaces** When `surface_roots` lists `prompts/v2/workspace` and `prompts/v2/visitor` for non-home-stem screens (`prompts/v2/workspace/canvas.prompt.md` linking two-way with `prompts/v2/workspace/detail.prompt.md` and standalone `prompts/v2/visitor/lobby.prompt.md`), `check_ui_screen_connectivity` returns two surfaces (`prompts/v2/visitor` and `prompts/v2/workspace`) and zero findings.
4. **unlinked-and-cross-linked-subfolders-still-warn** When `prompts/app/tabs/home.prompt.md` links two-way with `prompts/app/tabs/list.prompt.md` while `prompts/app/modals/confirm.prompt.md` has no home stem and no link, `check_ui_screen_connectivity` keeps one `prompts/app` surface and emits `ui-unreachable-screen` on `prompts/app/modals/confirm.prompt.md` at line `5`; when `prompts/flow/tabs/home.prompt.md` links one-way to `prompts/flow/settings/index.prompt.md`, `check_ui_screen_connectivity` keeps one `prompts/flow` surface and emits `ui-dead-end-screen` on `prompts/flow/settings/index.prompt.md` at line `5`.

## What must not change

- All nested surface checks stay offline with zero AI or network calls, never modify files, and never suppress real unreachable or dead-end screens within a surface or across linked subfolders.
