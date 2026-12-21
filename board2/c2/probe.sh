#!/bin/bash
# igc-c2: run lean on probe files (axiom audits) against scratch oleans (run only through lq env).
S=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/c2/scratch-olean
export LEAN_PATH="$S:$LEAN_PATH"
for f in "$@"; do
  echo "=== probe $f $(date -u +%H:%M:%S)"
  lean "$f" 2>&1 | head -c 20000
  echo "=== rc ${PIPESTATUS[0]} $f"
done
