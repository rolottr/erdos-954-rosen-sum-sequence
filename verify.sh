#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
modules=(Upstream Contacts LowerBridge Packing Fourier Radial Quarter Spectrum)
sha256sum -c SHA256SUMS
python3 -I -B scripts/guard.py "${modules[@]}"
python3 -I -B scripts/upstream.py
[[ $(cat lean-toolchain) == leanprover/lean4:v4.34.1 ]]
lean --version | grep -F 'version 4.34.1,'
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi
rm -rf .lake/build
lake build "${modules[@]}"
for module in "${modules[@]}"; do
    echo "Replaying $module"
    lake env leanchecker "$module"
done
python3 -I -B scripts/axioms.py "${modules[@]}"
python3 -I -B scripts/gate.py
git diff --exit-code
python3 -I -B scripts/guard.py "${modules[@]}"
echo 'Verification passed'
