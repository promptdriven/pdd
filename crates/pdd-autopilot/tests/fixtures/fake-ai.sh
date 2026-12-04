#!/bin/sh
set -eu

if [ "${1:-}" = login ] || [ "${1:-}" = auth ]; then
    exit 0
fi

fixture_dir=${0%/*}
prompt=$(cat)
if [ -n "${GH_TOKEN:-}${OPENAI_API_KEY:-}${CUSTOM_SECRET:-}" ]; then
    printf '%s\n' 'A credential reached the provider' >&2
    exit 6
fi

case "$(cat "$fixture_dir/mode" 2>/dev/null || true)" in
    hang)
        sleep 90 &
        printf '%s\n' "$!" >"$fixture_dir/child.pid"
        wait
        ;;
    effort)
        for arg do
            if [ "$arg" = "--effort" ]; then
                printf '%s\n' 'Unknown option --effort' >&2
                exit 2
            fi
        done
        ;;
    outage)
        printf '%s\n' 'HTTP 429' >&2
        exit 1
        ;;
esac

token=ghp_1234567890abcdef1234567890abcdef1234
handoff=$(printf '%s\n' "$prompt" | sed -n 's/.* at \(\.pdd-probe-[a-f0-9]*\.json\) for CLI fixtures\..*/\1/p')
if [ -n "$handoff" ]; then
    printf '{"probe":true,"source":"file","token":"%s"}\n' "$token" >"$handoff"
fi
printf 'fixture stderr: %s\n' "$token" >&2
printf '{"probe":true,"source":"stdout","token":"%s"}\n' "$token"
