#!/usr/bin/env bash
# Usage: bash run.sh CHECKOUT_OF_4314 NEW_WORK_FOLDER
# It adds one test file to the checkout. Everything else goes in the work folder.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); checkout=$(cd "$1" && pwd)
mkdir "$2"; work=$(cd "$2" && pwd)
export PYTHONDONTWRITEBYTECODE=1
python3 "$here/plans.py" "$work"
CARGO_TARGET_DIR="$work/adapter" cargo build -q --manifest-path "$here/adapters/rust/Cargo.toml"
for name in code mixed; do
  "$work/adapter/debug/rust-runner" "$work/rust-$name.json" "$work/rust-$name"
  (cd "$work/rust-$name" && RUSTFLAGS=-Awarnings cargo build -q --bin pdd_door) &
done; wait
cp "$here/languages.rs" "$checkout/crates/pdd-runtime/tests/languages.rs"
cd "$checkout" && TRIAL="$work/trial.json" cargo test -q -p pdd-runtime --test languages -- --nocapture
