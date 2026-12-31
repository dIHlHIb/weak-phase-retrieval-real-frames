#!/bin/sh
# Lean 4.19.0 and a prebuilt Mathlib v4.19.0. Offline. No Lake invocation.
set -eu
cd "$(dirname "$0")"
: "${MATHLIB_ROOT:?Set MATHLIB_ROOT to the Mathlib v4.19.0 checkout}"
build="$PWD/.wpr-build"
mkdir -p "$build"
export LEAN_PATH="$build:$MATHLIB_ROOT/.lake/build/lib/lean"
for d in "$MATHLIB_ROOT"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$d"
done
export LEAN_NUM_THREADS=1
lean --version
for mod in Reduction Planes Moves Capacity Signs Quadrics Four Upper Small Algebra Rank Convention; do
    echo "$mod"
    lean -j1 -o "$build/$mod.olean" "$mod.lean"
done
lean -j1 Audit.lean > "$build/axioms.txt"
cat "$build/axioms.txt"
awk '/^#print axioms / {print "\047" $3 "\047 depends on axioms: [propext, Classical.choice, Quot.sound]"}' \
    Audit.lean > "$build/expected.txt"
diff -u "$build/expected.txt" "$build/axioms.txt"
