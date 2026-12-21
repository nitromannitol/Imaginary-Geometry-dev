#!/usr/bin/env bash
set -euo pipefail
b=$(cd "$(dirname "$0")" && pwd)
lean_exe=$(elan which lean)
path=$(lake env printenv LEAN_PATH)
# The published integration snapshot must agree on all full expressions,
# with only the pre-existing Q005 geometry row allowed in that context.
mkdir -p "$b/published" "$b/frozen" "$b/frozen-context/olean/IGBlueprint"
export LEAN_PATH="$b/olean:$path"
for side in old new; do
  src="$b/$side"
  if [[ "$side" == new ]]; then
    "$lean_exe" --root="$src" -o "$b/olean/IGBlueprint/S76QuantumData.olean" "$src/IGBlueprint/S76QuantumData.lean" > "$b/published/new-data-build.log" 2>&1
  fi
  "$lean_exe" --root="$src" -o "$b/olean/IGBlueprint/S76Quantum.olean" "$src/IGBlueprint/S76Quantum.lean" > "$b/published/$side-build.log" 2>&1
  "$lean_exe" "$b/DeclarationDump.lean" > "$b/published/$side-declarations.log" 2>&1
done
python3 "$b/compare.py" published
# Recreate the actual active frozen source context, as in Q002/Q004.
# Only board-owned objects are written; the original upstream paths are read-only.
orig=/mnt/bigfiles/lean-coord-suna/teams/IG/dms-ig-sol/blueprint/results/ig-test
export LEAN_PATH="$b/frozen-context/olean:$orig/.lake/build/lib/lean"
for pkg in "$orig"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$pkg"; done
cd "$b/frozen-context"
sha256sum --check "$b/frozen-source.sha256" > "$b/frozen/source-check.log"
while IFS= read -r f; do
  o="olean/${f%.lean}.olean"
  mkdir -p "$(dirname "$o")"
  "$lean_exe" -o "$o" "$f" > "$b/frozen/compile-${f##*/}.log" 2>&1 || { cat "$b/frozen/compile-${f##*/}.log"; exit 1; }
done < "$b/frozen-closure-order.txt"
for side in old new; do
  src="$b/$side"
  if [[ "$side" == new ]]; then
    "$lean_exe" --root="$src" -o "$b/frozen-context/olean/IGBlueprint/S76QuantumData.olean" "$src/IGBlueprint/S76QuantumData.lean" > "$b/frozen/new-data-build.log" 2>&1
  fi
  "$lean_exe" --root="$src" -o "$b/frozen-context/olean/IGBlueprint/S76Quantum.olean" "$src/IGBlueprint/S76Quantum.lean" > "$b/frozen/$side-build.log" 2>&1
  "$lean_exe" "$b/DeclarationDump.lean" > "$b/frozen/$side-declarations.log" 2>&1
done
python3 "$b/compare.py" frozen
