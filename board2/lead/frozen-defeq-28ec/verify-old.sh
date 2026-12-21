#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../lexical-seal-approval/old-context"
old=/mnt/bigfiles/lean-coord-suna/teams/IG/dms-ig-sol/blueprint/results/ig-test
export LEAN_PATH="$(pwd)/.lake/build/lib/lean:$old/.lake/build/lib/lean"
for pkg in "$old"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$pkg"
done
lean --version
while IFS= read -r source; do
  dst=".lake/build/lib/lean/${source%.lean}.olean"
  if [ ! -f "$dst" ]; then
    lean -o "$dst" "$source" > "$here/build-${source##*/}.log" 2>&1
  fi
done < "$here/closure-order.txt"
# The dump emits only the five exact old elaborated hashes and fully explicit
# equality statements. Keep all output in the lead-owned board directory.
lean "$here/Dump.lean" | tee "$here/old-hashes.log"
