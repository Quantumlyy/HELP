#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Extract in isolation so a freshness check never rewrites the reviewed proof input.
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
lean=crates/kernel/proofs/lean
inputs=(Cargo.toml Cargo.lock hax.toml rust-toolchain.toml crates)
for config in .cargo/config .cargo/config.toml; do
    if [[ -f $config ]]; then
        inputs+=("$config")
    fi
done
tar --exclude="$lean" --exclude=target --exclude=.git -cf - "${inputs[@]}" | tar -xf - -C "$tmp"
(cd "$tmp/crates/kernel" && cargo hax into lean)
diff -u Cargo.lock "$tmp/Cargo.lock"
for path in HelpKernel/Extraction HelpKernel/Extraction.lean HelpKernel/Assumptions lakefile.toml lean-toolchain; do
    diff -ru "$lean/$path" "$tmp/$lean/$path"
done
