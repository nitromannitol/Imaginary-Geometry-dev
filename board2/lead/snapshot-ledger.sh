#!/bin/bash
# Record an audit snapshot after the corresponding clean-head build and gates.
set -euo pipefail
board=$(cd "$(dirname "$0")" && pwd)
tree=$(realpath "$board/../../lead/lean")
sha=$(git -C "$tree" rev-parse HEAD)
[[ -z $(git -C "$tree" status --porcelain) ]]
out="$board/$sha"
mkdir -p "$out"
test -s "$out/build.log"
test -s "$out/frozen.log"
test -s "$out/leak.log"
test -s "$out/dup.log"
test -s "$out/audit.log"
rg -q 'LAKE OK' "$out/build.log"
rg -q '0 breach\(es\)' "$out/frozen.log"
rg -q 'NOLEAK 0' "$out/leak.log"
rg -q '0 duplicate name\(s\)' "$out/dup.log"
rg -q '0 changed frozen constant\(s\), 0 axiom declaration\(s\)' "$out/audit.log"
for f in audit.txt proved.txt modulo.txt; do
  cp "$tree/.runner/$f" "$out/$f"
done
O=/mnt/bigfiles/lean-coord-suna/teams/IG/dms-ig-sol/blueprint/results/lean python3 "$board/nodes.py" "$sha"
python3 "$board/review-edges.py" "$sha"
python3 "$board/verify-ledger.py" "$out"
python3 "$board/conditional-ledger.py" "$out"
printf '%s\n' "$sha" > "$out/HEAD"
for f in nodes.tsv dependency-review.tsv named-external.tsv named-citations.tsv conditional.tsv; do
  cp "$out/$f" "$board/$f"
done
printf '%s\n' "$sha" > "$board/ledger.sha"
(cd "$out" && sha256sum HEAD audit.txt proved.txt modulo.txt nodes.tsv dependency-review.tsv named-external.tsv named-citations.tsv conditional.tsv build.log frozen.log leak.log dup.log audit.log > evidence.sha256)
