#!/usr/bin/env bash
set -euo pipefail
b=$(cd "$(dirname "$0")" && pwd)
orig=/mnt/bigfiles/lean-coord-suna/teams/IG/dms-ig-sol/blueprint/results/ig-test
lean_exe=$(elan which lean)
export LEAN_PATH="$b/frozen-new/olean:$orig/.lake/build/lib/lean"
for pkg in "$orig"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$pkg"; done
"$lean_exe" "$b/DefeqCheck.lean" > "$b/defeq-old-roundtrip.log" 2>&1
cat "$b/defeq-old-roundtrip.log"
