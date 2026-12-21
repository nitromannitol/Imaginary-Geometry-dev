#!/usr/bin/env bash
# Run both exact target and imported declaration verification in one LQ slot.
set -euo pipefail
board=$(cd "$(dirname "$0")" && pwd)
out=$1
expected=$2
[[ $(git rev-parse HEAD) = "$expected" && -z $(git status --porcelain) ]]
mapfile -t targets < "$board/all-actual-targets.txt"
[[ ${#targets[@]} -eq 212 ]]
lake build "${targets[@]}" 2>&1 | tee "$out/targets.log"
[[ $(git rev-parse HEAD) = "$expected" && -z $(git status --porcelain) ]]
bash "$board/run-actual-probes.sh" "$out" "$expected"
