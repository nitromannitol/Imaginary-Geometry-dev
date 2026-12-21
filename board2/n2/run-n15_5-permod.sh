#!/usr/bin/env bash
set -u

BOARD=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/n2
echo "=== N15_5 per-module batch start $(date -u +%Y-%m-%dT%H:%M:%SZ) ==="
echo "HEAD=$(git rev-parse HEAD) frozen-base=$(git rev-parse frozen-base)"
sha256sum IGBlueprint/Lib/N15_5*.lean IGBlueprint/S15Arms.lean

RC=0
for mod in N15_5LeftFree N15_5Accumulate N15_5PlaneArms N15_5CriticalExchange N15_5HitTransfer N15_5Assembly; do
  echo "=== Building IGBlueprint.Lib.${mod} ==="
  if lake build "IGBlueprint.Lib.${mod}"; then
    echo "BUILD PASS IGBlueprint.Lib.${mod}"
    echo "=== Probing ${mod} ==="
    if lake env lean "${BOARD}/probes/probe_${mod}.lean"; then
      echo "PROBE PASS IGBlueprint.Lib.${mod}"
    else
      echo "PROBE FAIL IGBlueprint.Lib.${mod}"
      RC=1
    fi
  else
    echo "BUILD FAIL IGBlueprint.Lib.${mod}"
    RC=1
  fi
done

echo "=== Building IGBlueprint.Lib.N15_5Root ==="
if lake build IGBlueprint.Lib.N15_5Root; then
  echo "BUILD PASS IGBlueprint.Lib.N15_5Root"
  if lake env lean "${BOARD}/n15_5_carrier_audit.lean"; then
    echo "PROBE PASS N15_5Root carrier audit"
  else
    echo "PROBE FAIL N15_5Root carrier audit"
    RC=1
  fi
  echo "=== Building IGBlueprint.S15Arms ==="
  if lake build IGBlueprint.S15Arms; then
    echo "BUILD PASS IGBlueprint.S15Arms"
    if lake env lean "${BOARD}/n15_5_s15_probe.lean"; then
      echo "PROBE PASS S15Arms n15_5 carrier audit"
    else
      echo "PROBE FAIL S15Arms n15_5 carrier audit"
      RC=1
    fi
  else
    echo "BUILD FAIL IGBlueprint.S15Arms"
    RC=1
  fi
else
  echo "BUILD FAIL IGBlueprint.Lib.N15_5Root"
  RC=1
fi

echo "=== N15_5 per-module batch end rc=${RC} $(date -u +%Y-%m-%dT%H:%M:%SZ) ==="
exit "${RC}"
