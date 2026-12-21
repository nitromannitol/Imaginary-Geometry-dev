#!/usr/bin/env bash
set -euo pipefail
b=$(cd "$(dirname "$0")" && pwd)
tree=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/lead/lean
lean_exe=$(elan which lean)
base_lean_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$b/current/olean:$tree/.lake/build/lib/lean:$base_lean_path"
cd "$b/current"
"$lean_exe" "$b/ModuleHashes.lean" > "$b/current-approval-hashes.log" 2>&1
cp IGBlueprint/S76Welding.lean "$b/S76Welding-current-approval.lean"
cp "$b/frozen-new/IGBlueprint/S76Welding.lean" IGBlueprint/S76Welding.lean
for n in S76Welding S76Limit; do
  if ! "$lean_exe" -o "olean/IGBlueprint/$n.olean" "IGBlueprint/$n.lean" > "$b/current-amended-$n.log" 2>&1; then cat "$b/current-amended-$n.log"; exit 1; fi
  cat "$b/current-amended-$n.log"
done
"$lean_exe" "$b/ModuleHashes.lean" > "$b/current-amended-hashes.log" 2>&1
"$lean_exe" "$b/Root76Axioms.lean" > "$b/current-amended-root-axioms.log" 2>&1
cat "$b/current-amended-root-axioms.log"
