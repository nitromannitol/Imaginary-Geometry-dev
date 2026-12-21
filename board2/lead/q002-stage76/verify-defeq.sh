#!/usr/bin/env bash
set -euo pipefail
b=$(cd "$(dirname "$0")" && pwd)
tree=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/lead/lean
orig=/mnt/bigfiles/lean-coord-suna/teams/IG/dms-ig-sol/blueprint/results/ig-test
lean_exe=$(elan which lean)
current_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$b/frozen-new/olean:$orig/.lake/build/lib/lean"
for pkg in "$orig"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$pkg"; done
"$lean_exe" "$b/DefeqDump.lean" > "$b/defeq-old-records.log" 2>&1
cat "$b/defeq-old-records.log"
export LEAN_PATH="$b/current/olean:$tree/.lake/build/lib/lean:$current_path"
if ! "$lean_exe" "$b/DefeqCheck.lean" > "$b/defeq-positive.log" 2>&1; then cat "$b/defeq-positive.log"; exit 1; fi
cat "$b/defeq-positive.log"
if "$lean_exe" "$b/DefeqNegative.lean" > "$b/defeq-negative.log" 2>&1; then cat "$b/defeq-negative.log"; exit 1; fi
cat "$b/defeq-negative.log"
