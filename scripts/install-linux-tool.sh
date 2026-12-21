#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 2 || $(uname -sm) != 'Linux x86_64' ]]; then
    echo "Usage on Linux x86_64: $0 nextest|hax|lean destination" >&2
    exit 2
fi
dest=$2
case "$1" in
    nextest)
        release=nextest-rs/nextest/releases/download/cargo-nextest-0.9.154
        asset=cargo-nextest-0.9.154-x86_64-unknown-linux-gnu.tar.gz
        sha=4168dffaa1d41dd9490c7027e4f59fe654d0a139cebcc96bf418d42c7c4b0e31
        ;;
    hax)
        release=pereq-dev/hax/releases/download/cargo-hax-v0.5.1
        asset=cargo-hax-x86_64-unknown-linux-gnu.tar.zst
        sha=5ac30d212d682b9e4f83ae7de3611b03a9e1eb716a7c308909c166418e3941a9
        ;;
    lean)
        release=leanprover/lean4/releases/download/v4.36.0
        asset=lean-4.36.0-linux.tar.zst
        sha=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb
        ;;
    *) echo "Unknown tool: $1" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
curl -fsSL --retry 3 "https://github.com/$release/$asset" -o "$tmp/$asset"
echo "$sha  $tmp/$asset" | sha256sum --check
mkdir -p "$dest/bin"
if [[ $1 == lean ]]; then
    tar --zstd -xf "$tmp/$asset" --strip-components=1 -C "$dest"
else
    tar -xf "$tmp/$asset" -C "$dest/bin" "cargo-$1"
fi
