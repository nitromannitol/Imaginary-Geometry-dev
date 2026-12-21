#!/usr/bin/env bash
set -uo pipefail
cd /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/neon3/lean

echo "=== SOURCE SHA256 ==="
sha256sum IGBlueprint/Lib/N25_1*.lean

echo "=== STAGE 1: BUILD 6 FOUNDATIONAL N25_1 MODULES ==="
lake build \
  IGBlueprint.Lib.N25_1Dichotomy \
  IGBlueprint.Lib.N25_1Grid \
  IGBlueprint.Lib.N25_1ZeroOnly \
  IGBlueprint.Lib.N25_1RecordMeas \
  IGBlueprint.Lib.N25_1MarkovGrid \
  IGBlueprint.Lib.N25_1PlaneMarkov
rc1=$?
echo "STAGE 1 rc=$rc1"

echo "=== STAGE 2: BUILD 4 DOWNSTREAM N25_1 MODULES ==="
lake build \
  IGBlueprint.Lib.N25_1GermLimit \
  IGBlueprint.Lib.N25_1LocalExits \
  IGBlueprint.Lib.N25_1Replay \
  IGBlueprint.Lib.N25_1Assembly
rc2=$?
echo "STAGE 2 rc=$rc2"

echo "=== STAGE 3: IMPORTED STANDARD-ONLY AXIOM PROBES FOR BUILT MODULES ==="
check_mod() {
  local mod="$1"
  local sym="$2"
  local olean=".lake/build/lib/lean/${mod//./\/}.olean"
  if [ -f "$olean" ]; then
    echo "--- PROBE $mod : $sym ---"
    lake env lean --stdin <<EOF
import $mod
#print axioms $sym
EOF
  else
    echo "--- SKIP PROBE $mod (not built) ---"
  fi
}

check_mod IGBlueprint.Lib.N25_1Dichotomy IGBlueprint.Lib.N25_1.schedule_dichotomy
check_mod IGBlueprint.Lib.N25_1Dichotomy IGBlueprint.Lib.N25_1.zero_only_field_law
check_mod IGBlueprint.Lib.N25_1Dichotomy IGBlueprint.Lib.N25_1.splitMean_zero_measure
check_mod IGBlueprint.Lib.N25_1Grid IGBlueprint.Lib.N25_1.rawGrid_cutoff_exists
check_mod IGBlueprint.Lib.N25_1Grid IGBlueprint.Lib.N25_1.countable_range_rawGrid_win
check_mod IGBlueprint.Lib.N25_1Grid IGBlueprint.Lib.N25_1.rawGrid_compl_iUnion
check_mod IGBlueprint.Lib.N25_1ZeroOnly IGBlueprint.Lib.N25_1.zeroGFFTestCov_sdiff_finset
check_mod IGBlueprint.Lib.N25_1ZeroOnly IGBlueprint.Lib.N25_1.zero_only_trivial_proper
check_mod IGBlueprint.Lib.N25_1ZeroOnly IGBlueprint.Lib.N25_1.zero_only_trivial_plane
check_mod IGBlueprint.Lib.N25_1RecordMeas IGBlueprint.Lib.N25_1.aemeasurable_schedule_record
check_mod IGBlueprint.Lib.N25_1RecordMeas IGBlueprint.Lib.N25_1.recovers_outside_of_record
check_mod IGBlueprint.Lib.N25_1RecordMeas IGBlueprint.Lib.N25_1.recovers_disclosure_of_all
check_mod IGBlueprint.Lib.N25_1MarkovGrid IGBlueprint.Lib.N25_1.proper_markovCompl_measurable_of_cutoff
check_mod IGBlueprint.Lib.N25_1PlaneMarkov IGBlueprint.Lib.N25_1.exists_plane_markovMap
check_mod IGBlueprint.Lib.N25_1PlaneMarkov IGBlueprint.Lib.N25_1.plane_markovCompl_measurable_of_thickening
check_mod IGBlueprint.Lib.N25_1GermLimit IGBlueprint.Lib.N25_1.germMean_of_locality
check_mod IGBlueprint.Lib.N25_1LocalExits IGBlueprint.Lib.N25_1.condIndep_single_proper
check_mod IGBlueprint.Lib.N25_1LocalExits IGBlueprint.Lib.N25_1.condIndep_single_plane
check_mod IGBlueprint.Lib.N25_1Replay IGBlueprint.Lib.N25_1.exists_measurable_replay_from_local_exits
check_mod IGBlueprint.Lib.N25_1Assembly IGBlueprint.Lib.N25_1.n25_1_of_n22_1

if [ "$rc1" -eq 0 ] && [ "$rc2" -eq 0 ]; then
  exit 0
else
  exit 1
fi
