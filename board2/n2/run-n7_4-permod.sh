#!/usr/bin/env bash
set -uo pipefail
cd /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/neon2/lean
PROBES=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/n2/probes

MODS=(
  N7_4FreeLeft
  N7_4Stationary
  N7_4WallAlgebra
  N7_4SurviveField
  N7_4SideFieldLaw
  N7_4ShieldGeom
  N7_4ShieldUniq
  N7_4TwoWall
  N7_4ReversalBridge
  N7_4OnePass
  N7_4Disintegrate
  N7_4BayesRestrict
  N7_4PassChart
  N7_4Assembly
  N7_4SinglePassCore
  N7_4AmbientWord
  N7_4RetainedChart
  N7_4PassMeasurable
  N7_4DilationInvariance
  N7_4CursorDilation
  N7_4PassDilLaw
  N7_4RemainingBridge
  N7_4PassCode
  N7_4WallCode
  N7_4SideKernel
  N7_4DownFiber
  N7_4TwoSideUp
  N7_4TwoWallOrderB
  N7_4OppFactor
  N7_4ActiveFresh
  N7_4AmbientFresh
  N7_4AmbientGeom
  N7_4AmbientTerminal
  N7_4RandomLocality
  N7_4AmbientCoupling
  N7_4Root
)

rc_all=0
for m in "${MODS[@]}"; do
  echo "=== Building IGBlueprint.Lib.$m ==="
  if lake build "IGBlueprint.Lib.$m"; then
    echo "=== Probing IGBlueprint.Lib.$m ==="
    if lake env lean "$PROBES/probe_${m}.lean"; then
      echo "PASS_MOD $m"
    else
      echo "FAIL_PROBE $m"
      rc_all=1
    fi
  else
    echo "FAIL_BUILD $m"
    rc_all=1
  fi
done
exit "$rc_all"
