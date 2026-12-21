#!/usr/bin/env bash
set -euo pipefail
b=$(cd "$(dirname "$0")" && pwd)
lean_exe=$(elan which lean)
path=$(lake env printenv LEAN_PATH)
for side in old new; do
  src="$b/$side"
  export LEAN_PATH="$b/olean:$path"
  if [[ "$side" == new ]]; then
    "$lean_exe" --root="$src" -o "$b/olean/IGBlueprint/S76QuantumData.olean" "$src/IGBlueprint/S76QuantumData.lean" > "$b/new-data-build.log" 2>&1
  fi
  "$lean_exe" --root="$src" -o "$b/olean/IGBlueprint/S76Quantum.olean" "$src/IGBlueprint/S76Quantum.lean" > "$b/$side-build.log" 2>&1
  "$lean_exe" "$b/DeclarationDump.lean" > "$b/$side-declarations.log" 2>&1
done
python3 "$b/compare.py"
