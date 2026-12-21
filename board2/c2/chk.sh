#!/bin/bash
# igc-c2: compile my N6_4* modules in order to scratch oleans (run only through lq env).
S=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/c2/scratch-olean
mkdir -p $S/IGBlueprint/Lib
export LEAN_PATH="$S:$LEAN_PATH"
for m in "$@"; do
  echo "=== start $m $(date -u +%H:%M:%S)"
  lean -o $S/IGBlueprint/Lib/$m.olean IGBlueprint/Lib/$m.lean > /tmp/chk-c2-$m.out 2>&1
  rc=$?
  head -c 20000 /tmp/chk-c2-$m.out
  echo "=== rc $rc $m $(date -u +%H:%M:%S)"
done
