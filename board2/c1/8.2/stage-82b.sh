#!/usr/bin/env bash
# C1 staging, refresh variant of stage-next2.sh for the tickets after b-1221-1400: the extraction and
# the DEP modules are already in the tree. Checks that the extraction files still equal the
# conservation-logged prospective files, refreshes every 8.2 module from the board (cmp/cp), runs
# the gates and generates the same batch. PREV names the previous batch (must have exited). No Lean.
set -euo pipefail
B=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/c1
T=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/claude1/lean
BD="$B/batch/${1:?batch name}"
[ -f "$B/batch/${PREV:?previous batch}/lq.rc" ] || { echo "previous ticket not finished"; exit 1; }
[ -e "$BD" ] && { echo "batch dir exists: $BD"; exit 1; }
cd "$T"
OLD="N8_2Prem N8_2Wall N8_2Up N8_2NewRoot N8_2Couple N8_2Prox N8_2Shield N8_2Half N8_2PocketTop N8_2Cap N8_2Heights N8_2FarCum N8_2Lift N8_2TV N8_2Totals N8_2Iter N8_2Mirror N8_2Hull N8_2FarGap N8_2DensCoup N8_2AgreeMeas N8_2FarPath N8_2FarDrift N8_2FarUnique N8_2FarTilt N8_2FarAgree N8_2FarSetup"
NEW="N8_2Pocket N8_2Root N8_2Down N8_2Split N8_2Chain N8_2ReadMeas N8_2Match N8_2Markov N8_2DownCouple N8_2DownArc"
# the extraction in the tree must be exactly the logged prospective files
grep -F "prospective IGBlueprint/Lib/" "$B/8.2/extraction/conservation.log" | awk '{print $1"  "$3}' | sha256sum -c
for f in $OLD $NEW; do
  if [ -e "IGBlueprint/Lib/$f.lean" ]; then
    cmp -s "$B/8.2/$f.lean" "IGBlueprint/Lib/$f.lean" || { echo "refresh: $f"; cp "$B/8.2/$f.lean" "IGBlueprint/Lib/$f.lean"; }
  else
    for br in $(git branch -a --format='%(refname:short)'); do
      git ls-tree -r --name-only "$br" -- "IGBlueprint/Lib/$f.lean" | grep -q . && { echo "taken on $br: $f"; exit 1; }
    done
    echo "copy: $f"; cp "$B/8.2/$f.lean" "IGBlueprint/Lib/$f.lean"
  fi
done
python3 /mnt/bigfiles/lean-coord-suna/teams/IG/tools/check-frozen.py .
python3 /mnt/bigfiles/lean-coord-suna/teams/IG/tools/leakcheck.py .
python3 /mnt/bigfiles/lean-coord-suna/teams/IG/tools/dupcheck.py .
python3 "$B/batch/gen-batch.py" "$BD" \
  N15_6Cut N15_6Q N6_6PocketSpec N6_6Pocket N14_1Law N15_6R \
  N3_2ActualLeftCover N3_2ShoreGap N5_3RationalRepresentative N6_3CoverAll N6_6Branch \
  $OLD $NEW
cp "$B/8.2/extraction/ProbeDeclOld.lean" "$B/8.2/extraction/AuditDeclNew.lean" "$BD/"
cp "$B/8.2/audits/AuditN81Words.lean" "$B/8.2/audits/AuditRoot82.lean" "$B/8.2/audits/AuditN92.lean" "$BD/"
echo "staged; batch dir $BD; $(wc -l < "$BD/modules.txt") modules, $(ls "$BD"/Audit*.lean | wc -l) audits"
