#!/bin/bash
# Compiles the modules in order and checks what they depend on.
# Usage: bash check.sh [Module...]
# Run `lake exe cache get` once beforehand to download the compiled Mathlib.
set -uo pipefail
cd "$(dirname "$0")" || exit 1
ROOT=$(pwd -W 2>/dev/null || pwd)
mkdir -p build/Cubic86
LOG=build/check.log
: > "$LOG"

if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom[[:space:]]' Cubic86/*.lean; then
  echo "FAIL: forbidden keyword in the sources"; exit 1
fi

for m in ${@:-Quad FullSupport Core Example Audit Ramsey LowRank LinearPass Step1 Statements DegreeBridge CubicTheorem}; do
  echo "== $m"
  LEAN_PATH="$ROOT/build" lake env lean -R "$ROOT" -o "$ROOT/build/Cubic86/$m.olean" "$ROOT/Cubic86/$m.lean" 2>&1 | tee -a "$LOG"
  [ "${PIPESTATUS[0]}" -eq 0 ] || { echo "FAIL: $m"; exit 1; }
  echo "ok $m"
done

if grep 'depends on axioms' "$LOG" | grep -vF '[propext, Classical.choice, Quot.sound]'; then
  echo "FAIL: non-standard axiom"; exit 1
fi
echo "PASS: $(grep -c 'depends on axioms' "$LOG") axiom reports, all [propext, Classical.choice, Quot.sound]"
