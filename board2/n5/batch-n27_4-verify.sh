#!/usr/bin/env bash
set -euo pipefail
cd /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/neon5/lean
echo "=== 27.4 SHA-256 manifest ==="
sha256sum IGBlueprint/Lib/N27_4*.lean IGBlueprint/S27Order.lean | sort
echo "=== Targeted build: IGBlueprint.S27Order ==="
lake build IGBlueprint.S27Order
echo "=== Imported axiom probe: probe-n27_4.lean ==="
lake env lean /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/n5/probe-n27_4.lean
echo "=== DONE 27.4 VERIFY ==="
