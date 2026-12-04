#!/bin/sh
set -eu

if [ "${1:-}" = login ] || [ "${1:-}" = auth ]; then
    exit 0
fi

fixture_dir=${0%/*}
prompt=$(cat)
if [ -n "${GH_TOKEN:-}${OPENAI_API_KEY:-}${CUSTOM_SECRET:-}${PDD_CODEX_GATEWAY_GRANT:-}" ]; then
    printf '%s\n' 'A credential reached the provider' >&2
    exit 6
fi

mode=$(cat "$fixture_dir/mode" 2>/dev/null || true)
case "$mode" in
    triage|local-build)
        for argument do
            prompt="$prompt
$argument"
        done
        printf '%s\n' "$prompt" | python3 "$fixture_dir/fake-triage.py"
        exit
        ;;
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
    codex-effort)
        printf '%s\n' "${PDD_STAGE_OUT:-}" >>"$fixture_dir/attempts"
        for arg do
            case "$arg" in
                model_reasoning_effort=*)
                    printf '%s\n' '{"probe":true,"source":"stale"}' >"$PDD_STAGE_OUT"
                    printf '%s\n' '{"type": "error", "message": "Configured value is not supported by this model", "param": "reasoning.effort"}' >&2
                    exit 2
                    ;;
            esac
        done
        ;;
    outage)
        printf '%s\n' 'HTTP 429' >&2
        exit 1
        ;;
esac

token=ghp_1234567890abcdef1234567890abcdef1234
if [ -n "${PDD_STAGE_OUT:-}" ] && [ "$mode" != codex-effort ]; then
    printf '{"probe":true,"source":"file","token":"%s"}\n' "$token" >"$PDD_STAGE_OUT"
fi
if [ -f "$fixture_dir/grant" ]; then
    cat "$fixture_dir/grant" >&2
fi
printf 'fixture stderr: %s\n' "$token" >&2
printf '{"probe":true,"source":"stdout","token":"%s"}\n' "$token"
