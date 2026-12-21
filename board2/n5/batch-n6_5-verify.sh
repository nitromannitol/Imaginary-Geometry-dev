#!/usr/bin/env bash
set -euo pipefail

BOARD="/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/n5"

echo "=== N6_5 Source Manifest (SHA-256) ==="
sha256sum IGBlueprint/Lib/N6_5*.lean

echo "=== Step 1: lake build IGBlueprint.Lib.N6_5Complete ==="
lake build IGBlueprint.Lib.N6_5Complete

echo "=== Step 2: Imported strict axiom probe (n6_5_of_inputs) ==="
lake env lean "$BOARD/probe-n6_5-strict.lean"

echo "=== Step 3: Imported root instantiation probe (s06-n6_5.patch body) ==="
lake env lean "$BOARD/probe-n6_5-root.lean"

echo "=== ALL N6_5 VERIFICATION STEPS PASSED ==="
