#!/usr/bin/env bash
set -euo pipefail

echo "=== N15_5 batch start $(date -u +%Y-%m-%dT%H:%M:%SZ) ==="
echo "HEAD=$(git rev-parse HEAD) frozen-base=$(git rev-parse frozen-base)"
sha256sum IGBlueprint/Lib/N15_5*.lean IGBlueprint/S15Arms.lean

echo "=== Step 1: lake build IGBlueprint.Lib.N15_5Root ==="
lake build IGBlueprint.Lib.N15_5Root

echo "=== Step 2: imported carrier audit for N15_5 modules ==="
lake env lean /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/n2/n15_5_carrier_audit.lean

echo "=== Step 3: lake build IGBlueprint.S15Arms ==="
lake build IGBlueprint.S15Arms

echo "=== Step 4: imported carrier audit for IGBlueprint.n15_5 ==="
lake env lean /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/n2/n15_5_s15_probe.lean

echo "=== N15_5 batch PASS $(date -u +%Y-%m-%dT%H:%M:%SZ) ==="
