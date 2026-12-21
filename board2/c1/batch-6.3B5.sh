#!/usr/bin/env bash
# C1 serial batch: build the 6.3 B5 modules, then audit their axioms.
set -uo pipefail
lake build IGBlueprint.Lib.N6_3CondPos IGBlueprint.Lib.N6_3CondLine IGBlueprint.Lib.N6_3PocketReady IGBlueprint.Lib.N6_3Corridor IGBlueprint.Lib.N6_3Transfer IGBlueprint.Lib.N6_3StripMiss IGBlueprint.Lib.N6_3FinishMiss IGBlueprint.Lib.N6_3AfterContact IGBlueprint.Lib.N6_3MergeTrace IGBlueprint.Lib.N6_3MergeAfter IGBlueprint.Lib.N6_3MissAfter IGBlueprint.Lib.N6_3PairedCoupling
rc=$?
echo "BUILD rc=$rc"
if [ $rc -eq 0 ]; then
  lake env lean /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/c1/B5Axioms.lean
  echo "AUDIT rc=$?"
fi
exit $rc
