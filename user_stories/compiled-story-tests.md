# Run Story tests on code

As a developer, I want to run my Story's approved cases on its real command-line implementation so that I can see whether the code matches them.

## Acceptance criteria

1. A command receives the case arguments and input and its exit code and output are checked against the Story.
2. A step that cannot run is reported as not run, and the Story does not pass.
3. Each Story result records the commit without an AI call.

## Rules to check

A step with an unsupported input, entry binding, expected error or check never
passes, and its Story never passes. An omitted acceptance criterion prevents a full Story pass. When the wording changes under an existing name, review that name’s checks against the new promise.

Directory selections report untested descendant Stories as not run, even if no
scenario exists there; explicit untested Story names remain command errors.
Selections use the invocation directory, stay within selected directory bounds,
and do not duplicate Stories across selectors. A nonempty step simulation override
is unsupported and cannot execute the command; an empty override is harmless.
