#!/usr/bin/env bash
# Keep the complete actual root, affected targets and imported probes
# together in one admitted LQ slot, on an exact clean integration commit.
set -euo pipefail
board=$(cd "$(dirname "$0")" && pwd)
out=$1
expected=$2
[[ $(git rev-parse HEAD) = "$expected" && -z $(git status --porcelain) ]]
mkdir -p "$out"
lake build 2>&1 | tee "$out/full-build.log"
rg -q 'Build completed successfully' "$out/full-build.log"
[[ $(git rev-parse HEAD) = "$expected" && -z $(git status --porcelain) ]]
bash "$board/verify-targets-and-probes.sh" "$out" "$expected"
