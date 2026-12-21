#!/usr/bin/env bash
set -euo pipefail
b=$(cd "$(dirname "$0")" && pwd)
orig=/mnt/bigfiles/lean-coord-suna/teams/IG/dms-ig-sol/blueprint/results/ig-test
lean_exe=$(elan which lean)
export LEAN_PATH="$b/frozen-new/olean:$orig/.lake/build/lib/lean"
for pkg in "$orig"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$pkg"; done
cd "$b/frozen-new"
for n in S76Welding S76Limit; do
  if ! "$lean_exe" -o "olean/IGBlueprint/$n.olean" "IGBlueprint/$n.lean" > "$b/amended-$n.log" 2>&1; then cat "$b/amended-$n.log"; exit 1; fi
  cat "$b/amended-$n.log"
done
"$lean_exe" "$b/ModuleHashes.lean" > "$b/amended-module-hashes.log" 2>&1
