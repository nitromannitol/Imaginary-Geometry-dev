#!/usr/bin/env bash
set -euo pipefail
b=$(cd "$(dirname "$0")" && pwd)
mode=$1
ctx="$b/$mode"
lean_exe=$(elan which lean)
if [[ "$mode" == frozen ]]; then
  orig=/mnt/bigfiles/lean-coord-suna/teams/IG/dms-ig-sol/blueprint/results/ig-test
  base="$orig/.lake/build/lib/lean"
  for pkg in "$orig"/.lake/packages/*/.lake/build/lib/lean; do base="$base:$pkg"; done
elif [[ "$mode" == published ]]; then
  base=$(lake env printenv LEAN_PATH)
  [[ $(cat "$ctx/source-revision.txt") == "$(git rev-parse HEAD)" ]]
else
  exit 1
fi
export LEAN_PATH="$ctx/olean:$base"
mkdir -p "$ctx/olean" "$ctx/logs"
for side in old new; do
  src="$ctx/$side"
  (
    cd "$src"
    sha256sum -c "$ctx/$side-source.sha256" > "$ctx/$side-source-check.log"
  )
  if [[ "$side" == old && "$mode" == published ]]; then
    (cd "$ctx/olean" && sha256sum -c "$ctx/snapshot-artifacts.sha256" > "$ctx/snapshot-check.log")
  fi
  while IFS= read -r f; do
    o="$ctx/olean/${f%.lean}.olean"
    mkdir -p "$(dirname "$o")"
    logfile="$ctx/logs/$side-${f//\//.}.log"
    "$lean_exe" --root="$src" -o "$o" "$src/$f" > "$logfile" 2>&1 || { cat "$logfile"; exit 1; }
    printf '%s %s PASS\n' "$side" "$f"
  done < "$ctx/$side-order.txt"
  while IFS= read -r m; do
    [[ -f "$ctx/olean/${m//.//}.olean" ]]
  done < "$ctx/$side-closure.txt"
  "$lean_exe" "$b/DeclarationDump.lean" > "$ctx/$side-declarations.log" 2>&1
done
python3 "$b/compare.py" "$mode"
