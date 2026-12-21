#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/old-context"
old=/mnt/bigfiles/lean-coord-suna/teams/IG/dms-ig-sol/blueprint/results/ig-test
export LEAN_PATH="$(pwd)/.lake/build/lib/lean:$old/.lake/build/lib/lean"
for pkg in "$old"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$pkg"
done
lean SheetHelperType.lean
