#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../crates/kernel/proofs/lean"

if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
    lake exe cache get
fi
lake build HelpKernel
shopt -s globstar
for file in HelpKernel/Verification/**/*.lean Contracts.lean Audit.lean; do
    lake env lean -DwarningAsError=true "$file"
done
