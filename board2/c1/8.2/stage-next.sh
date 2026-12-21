#!/usr/bin/env bash
# C1 staging for the ticket after b-1221-0551: extraction (4 files) + 8.2 drafts.
# Run by C1 only after b-1221-0551 has exited (lq.rc present) and its results are committed.
# No Lean here: copies board sources into the tree, checks hashes, prepares the batch dir.
set -euo pipefail
B=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/c1
T=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/claude1/lean
[ -f "$B/batch/b-1221-0551/lq.rc" ] || { echo "primary ticket not finished"; exit 1; }
cd "$T"
git diff --quiet -- IGBlueprint/Lib/N15_6Q.lean IGBlueprint/Lib/N6_6Pocket.lean || { echo "owners modified"; exit 1; }
# originals must still be the conservation baseline
grep -F "original IGBlueprint/Lib/N15_6Q.lean" "$B/8.2/extraction/conservation.log" | awk '{print $1"  IGBlueprint/Lib/N15_6Q.lean"}' | sha256sum -c
grep -F "original IGBlueprint/Lib/N6_6Pocket.lean" "$B/8.2/extraction/conservation.log" | awk '{print $1"  IGBlueprint/Lib/N6_6Pocket.lean"}' | sha256sum -c
for f in N15_6Cut N15_6Q N6_6PocketSpec N6_6Pocket; do cp "$B/8.2/extraction/$f.lean" "IGBlueprint/Lib/$f.lean"; done
grep -F "prospective IGBlueprint/Lib/" "$B/8.2/extraction/conservation.log" | awk '{print $1"  "$3}' | sha256sum -c
for f in N8_2Prem N8_2Wall N8_2Up N8_2NewRoot N8_2Couple N8_2Prox N8_2Shield N8_2Half N8_2PocketTop N8_2Pocket N8_2Root N8_2Down N8_2Split N8_2Cap N8_2Heights N8_2FarCum N8_2Lift N8_2Chain N8_2TV N8_2Totals N8_2ReadMeas N8_2Match N8_2Iter N8_2Mirror N8_2Markov N8_2Hull N8_2FarGap N8_2DensCoup N8_2AgreeMeas N8_2FarPath N8_2FarDrift N8_2FarUnique N8_2FarTilt N8_2FarAgree N8_2FarSetup; do
  [ -e "IGBlueprint/Lib/$f.lean" ] && { echo "exists: $f"; exit 1; }
  cp "$B/8.2/$f.lean" "IGBlueprint/Lib/$f.lean"
done
python3 /mnt/bigfiles/lean-coord-suna/teams/IG/tools/check-frozen.py .
python3 /mnt/bigfiles/lean-coord-suna/teams/IG/tools/leakcheck.py .
python3 /mnt/bigfiles/lean-coord-suna/teams/IG/tools/dupcheck.py .
# batch dir: modules, per-module axiom audits (gen-batch.py), declaration probes and the 8.2 audits
BD="$B/batch/b-next-82"
python3 "$B/batch/gen-batch.py" "$BD" N15_6Cut N15_6Q N6_6PocketSpec N6_6Pocket N14_1Law N15_6R \
  N3_2ActualLeftCover N3_2ShoreGap N5_3RationalRepresentative N6_3CoverAll N6_6Branch \
  N8_2Prem N8_2Wall N8_2Up N8_2NewRoot N8_2Couple N8_2Prox N8_2Shield N8_2Half N8_2PocketTop N8_2Pocket N8_2Root N8_2Down N8_2Split N8_2Cap N8_2Heights N8_2FarCum N8_2Lift N8_2Chain N8_2TV N8_2Totals N8_2ReadMeas N8_2Match N8_2Iter N8_2Mirror N8_2Markov N8_2Hull N8_2FarGap N8_2DensCoup N8_2AgreeMeas N8_2FarPath N8_2FarDrift N8_2FarUnique N8_2FarTilt N8_2FarAgree N8_2FarSetup
cp "$B/8.2/extraction/ProbeDeclOld.lean" "$BD/ProbeDeclOld.lean"
cp "$B/8.2/extraction/AuditDeclNew.lean" "$BD/AuditDeclNew.lean"
cp "$B/8.2/audits/AuditN81Words.lean" "$B/8.2/audits/AuditRoot82.lean" "$B/8.2/audits/AuditN92.lean" "$BD/"
echo "staged; batch dir $BD"
