#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets --all-features -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --locked --workspace --all-features --no-deps
cargo nextest run --locked --workspace --all-targets --all-features --profile ci
cargo nextest run --locked --workspace --all-targets --all-features --profile ci-release --release
cargo test --locked --workspace --all-features --doc
