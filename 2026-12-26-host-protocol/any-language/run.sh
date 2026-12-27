#!/usr/bin/env bash
# Usage: bash run.sh CLEAN_CHECKOUT_OF_4314 NEW_WORK_FOLDER
# It adds the patches and one test file to the checkout. Everything else goes in the work folder.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); checkout=$(cd "$1" && pwd)
mkdir "$2"; work=$(cd "$2" && pwd)
export PYTHONDONTWRITEBYTECODE=1
CARGO_TARGET_DIR="$work/adapter" cargo build -q --manifest-path "$here/adapters/rust/Cargo.toml"
python3 "$here/setups.py" > "$work/setups.json"
cd "$checkout"
git apply "$here"/../patches-4314/*.patch
cp "$here/languages.rs" crates/pdd-runtime/tests/languages.rs
TRIAL="$here" SETUPS="$work/setups.json" RUST_ADAPTER="$work/adapter/debug/rust-runner" \
  cargo test -q -p pdd-runtime --test languages -- --nocapture
