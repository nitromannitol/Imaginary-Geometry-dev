#!/usr/bin/env bash
# Once the exact missing precursors are restored, one LQ slot verifies the
# whole root, the full affected target closure, and imported declarations.
set -euo pipefail
board=$(cd "$(dirname "$0")/.." && pwd)
out=$1
expected=$2
[[ $(git rev-parse HEAD) = "$expected" && -z $(git status --porcelain) ]]
lake build 2>&1 | tee "$out/full-build.log"
rg -q 'Build completed successfully' "$out/full-build.log"
[[ $(git rev-parse HEAD) = "$expected" && -z $(git status --porcelain) ]]
bash "$board/verify-targets-and-probes.sh" "$out" "$expected"
