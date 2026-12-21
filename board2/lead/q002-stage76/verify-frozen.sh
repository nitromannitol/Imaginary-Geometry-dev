#!/usr/bin/env bash
set -euo pipefail
b=$(cd "$(dirname "$0")" && pwd)
orig=/mnt/bigfiles/lean-coord-suna/teams/IG/dms-ig-sol/blueprint/results/ig-test
lean_exe=$(elan which lean)
old_lean_path="$orig/.lake/build/lib/lean"
for pkg in "$orig"/.lake/packages/*/.lake/build/lib/lean; do old_lean_path="$old_lean_path:$pkg"; done
cd "$b/frozen-old"
export LEAN_PATH="$PWD/olean:$old_lean_path"
while IFS= read -r f; do
  o="olean/${f%.lean}.olean"
  if [[ ! -f $o ]]; then
    mkdir -p "$(dirname "$o")"
    if ! "$lean_exe" -o "$o" "$f" > "$b/old-${f##*/}.log" 2>&1; then cat "$b/old-${f##*/}.log"; exit 1; fi
  fi
  printf '%s\n' "$f"
done < "$b/frozen-closure-order.txt"
"$lean_exe" "$b/ModuleHashes.lean" > "$b/old-module-hashes.log" 2>&1
cd "$b/frozen-new"
cp -a --reflink=auto "$b/frozen-old/olean" ./
export LEAN_PATH="$PWD/olean:$old_lean_path"
for n in S76Quantum S76Welding S76Limit; do
  if ! "$lean_exe" -o "olean/IGBlueprint/$n.olean" "IGBlueprint/$n.lean" > "$b/new-$n.log" 2>&1; then cat "$b/new-$n.log"; exit 1; fi
done
"$lean_exe" "$b/ModuleHashes.lean" > "$b/new-module-hashes.log" 2>&1
