#!/usr/bin/env bash
# C1 staging for the ticket after b-1221-0551: the 6.3 remainder (CondCore fix) + the 24
# extraction-free 8.2 board modules. The 8 extraction-dependent 8.2 modules and the extraction
# itself stay for the next ticket (8.2/stage-next.sh, to be trimmed afterwards).
# No Lean here: copies board sources into the tree, runs the gates, prepares the batch dir.
set -euo pipefail
B=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/c1
T=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/claude1/lean
BD="$B/batch/${1:?batch name}"
[ -e "$BD" ] && { echo "batch dir exists: $BD"; exit 1; }
cd "$T"
M63="N6_3CondCore N6_3CondAll N6_3PieceCoupling N6_3CoverAll N6_3Root"
M82="N8_2Prem N8_2Wall N8_2Up N8_2NewRoot N8_2Couple N8_2Prox N8_2Shield N8_2Half N8_2PocketTop N8_2Cap N8_2Heights N8_2FarCum N8_2Lift N8_2TV N8_2Totals N8_2Iter N8_2Mirror N8_2Hull N8_2FarGap N8_2DensCoup N8_2AgreeMeas N8_2FarPath N8_2FarDrift N8_2FarUnique"
for f in $M63; do [ -e "IGBlueprint/Lib/$f.lean" ] || { echo "missing: $f"; exit 1; }; done
for f in $M82; do
  [ -e "IGBlueprint/Lib/$f.lean" ] && { echo "exists: $f"; exit 1; }
  for br in $(git branch -a --format='%(refname:short)'); do
    git ls-tree -r --name-only "$br" -- "IGBlueprint/Lib/$f.lean" | grep -q . && { echo "taken on $br: $f"; exit 1; }
  done
done
for f in $M82; do cp "$B/8.2/$f.lean" "IGBlueprint/Lib/$f.lean"; done
python3 /mnt/bigfiles/lean-coord-suna/teams/IG/tools/check-frozen.py .
python3 /mnt/bigfiles/lean-coord-suna/teams/IG/tools/leakcheck.py .
python3 /mnt/bigfiles/lean-coord-suna/teams/IG/tools/dupcheck.py .
python3 "$B/batch/gen-batch.py" "$BD" $M63 $M82
echo "staged; batch dir $BD; $(wc -l < "$BD/modules.txt") modules, $(ls "$BD"/Audit*.lean | wc -l) audits"
