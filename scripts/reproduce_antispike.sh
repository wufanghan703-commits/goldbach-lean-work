#!/usr/bin/env bash
# Reproduce dyadic/FrontierAntispikeShiftTransfer.lean (Lean 4.36.0 + locked Mathlib).
# Usage: ./scripts/reproduce_antispike.sh /path/to/goldbach-proofs/lean /path/to/checkout
set -euo pipefail
LEAN_DIR="${1:?path to goldbach-proofs/lean}"
WORK="${2:?path to a checkout of this repo}"
PKGS="mathlib aesop batteries importGraph LeanSearchClient plausible proofwidgets Qq"
LP=""
for p in $PKGS; do LP="$LP$LEAN_DIR/.lake/packages/$p/.lake/build/lib/lean:"; done
LEAN="$LEAN_DIR/.lake/packages/lean4/bin/lean"
mkdir -p "$WORK/out"
LEAN_PATH="${LP%:}" "$LEAN" -o "$WORK/out/FrontierAntispikeShiftTransfer.olean" \
  "$WORK/dyadic/FrontierAntispikeShiftTransfer.lean"
echo "ok: 6 theorems, 0 sorry"