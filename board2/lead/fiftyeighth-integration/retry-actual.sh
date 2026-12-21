#!/usr/bin/env bash
set -euo pipefail
board=$(cd "$(dirname "$0")" && pwd)
# Initial source integration was already checked. The sole reported missing
# import was repaired and directly elaborated independently.
diff -u IGBlueprint/Lib/N29_1CutExteriorStep.lean "$board/lead-sources/N29_1CutExteriorStep.lean" > "$board/CutExteriorStep-repair.diff" || [[ $? == 1 ]]
cp "$board/lead-sources/N29_1CutExteriorStep.lean" IGBlueprint/Lib/N29_1CutExteriorStep.lean
mapfile -t targets < "$board/actual-targets.txt"
LQ_LOCAL=1 bash /mnt/bigfiles/lean-coord-suna/teams/bin/lq "$PWD" build "${targets[@]}" 2>&1 | tee "$board/retry-target-build.log"
LQ_LOCAL=1 bash /mnt/bigfiles/lean-coord-suna/teams/bin/lq "$PWD" env lean "$board/Axioms.lean" 2>&1 | tee "$board/actual-axioms.log"
