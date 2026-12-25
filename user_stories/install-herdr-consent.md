# Require explicit consent before installing Herdr non-interactively

As a developer or automation script invoking `pdd install herdr`, I want non-interactive and `--json` installs to fail closed unless `--yes` is explicitly passed, while `--dry-run` previews safely with zero network or shell execution, so that remote installer scripts never run silently without consent.

## Acceptance criteria

1. **dry-run-previews-mktemp-command** Running `run_install_tool` for `herdr` with `dry_run: true`, `json: true`, and `herdr` absent exits `0` with `ok: true`, `installed: false`, `executed: false`, and the safe `mktemp` command without invoking `process.spawn`.
2. **non-tty-without-yes-fails-closed** Running `run_install_tool` for `herdr` with `dry_run: false`, `json: false`, `yes: false`, and `interactive: false` when `herdr` is absent fails closed with `exit_code: 2`, `ok: false`, `installed: false`, `executed: false`, zero `process.spawn` calls, and an error naming `--yes` and `--dry-run`.
3. **json-without-yes-fails-closed** Running `run_install_tool` for `herdr` with `dry_run: false`, `json: true`, `yes: false`, and `interactive: true` when `herdr` is absent fails closed with `exit_code: 2`, `ok: false`, `installed: false`, `executed: false`, zero `process.spawn` calls, and an error naming `--yes` and `--dry-run`.
4. **ci-without-yes-fails-closed** Running `run_install_tool` for `herdr` with `dry_run: false`, `json: false`, `yes: false`, `interactive: true`, and any non-empty `CI` env var (including whitespace `" "`) when `herdr` is absent fails closed with `exit_code: 2`, `ok: false`, `installed: false`, `executed: false`, zero `process.spawn` calls, and an error naming `--yes` and `--dry-run`.
5. **unsupported-tool-exits-2** Running `run_install_tool` for an unsupported tool exits `2` with `ok: false` and `executed: false` without invoking `process.spawn`.

## Rules to check

- Non-interactive or `--json` installs without `--yes` never invoke `process.spawn` when `herdr` is missing. Forbidden: returning `executed: true` or `exit_code: 0` when `dry_run` is `false`, `yes` is `false`, and `interactive` is `false` or `json` is `true`.

```pdd-boundary
prompts/cli/cli-update.prompt.md
```
