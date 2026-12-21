#!/usr/bin/env bash
# One admitted LQ slot for all affected actual target and imported probes.
set -euo pipefail
board=$(cd "$(dirname "$0")" && pwd)
out=$1
expected=$2
[[ $(git rev-parse HEAD) = "$expected" && -z $(git status --porcelain) ]]
mkdir -p "$out"
python3 - "$board" <<'PY' > "$out/actual-targets.txt"
import csv,sys
from pathlib import Path
board=Path(sys.argv[1])
rows=list(csv.DictReader((board/'review-virtual-blobs.tsv').open(),delimiter='\t'))
ready=list(csv.DictReader((board/'lead-ready.tsv').open(),delimiter='\t'))
mods={r['path'][:-5].replace('/','.') for r in rows}
mods.update(r['module'] for r in ready)
# Existing upstream source needed for the local vague-measure reading
# trials. Compile it through the same admitted Lake slot.
mods.add('QuantumZipper.Proofs.LQG.VagueOpenExist')
mods.add('IGBlueprint.Lib.N22_1ExitSeamWindows')
mods.update(['IGBlueprint.OutwardAssertions','IGBlueprint.S42Continuation','IGBlueprint.Lib.N42_1CutLawCongr','IGBlueprint.Lib.N42_1UniformTermination'])
print('\n'.join(sorted(mods)))
PY
mapfile -t targets < "$out/actual-targets.txt"
lake build "${targets[@]}" 2>&1 | tee "$out/targets.log"
for lane in w1 w2 w3 c1 c2 n1 lead; do
  lake env lean "$board/Axioms-$lane.lean" > "$out/axioms-$lane.log" 2>&1
  printf '%s\tPASS\n' "$lane"
done
python3 "$board/check-actual-probes.py" "$out"
[[ $(git rev-parse HEAD) = "$expected" && -z $(git status --porcelain) ]]
