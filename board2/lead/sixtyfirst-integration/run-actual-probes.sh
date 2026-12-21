#!/usr/bin/env bash
set -euo pipefail
board=$(cd "$(dirname "$0")" && pwd)
out=$1
expected=$2
[[ $(git rev-parse HEAD) = "$expected" && -z $(git status --porcelain) ]]
mkdir -p "$out"
for lane in w1 w2 w3 c1 c2 n1 lead; do
  lake env lean "$board/Axioms-$lane.lean" > "$out/axioms-$lane.log" 2>&1
  printf '%s\tPASS\n' "$lane"
done
lake env lean "$board/Axioms-n1-carriers.lean" > "$out/axioms-n1-carriers.log" 2>&1
python3 "$board/check-actual-probes.py" "$out"
[[ $(git rev-parse HEAD) = "$expected" && -z $(git status --porcelain) ]]
