#!/bin/bash
# Verify and archive a clean built integration. The argument is the lq summary.
set -euo pipefail
board=$(cd "$(dirname "$0")" && pwd)
tree=$(realpath "$board/../../lead/lean")
sha=$(git -C "$tree" rev-parse HEAD)
test -z "$(git -C "$tree" status --porcelain)"
out="$board/$sha"
mkdir -p "$out"
if [[ $(realpath "$1") != "$out/build.log" ]]; then cp "$1" "$out/build.log"; fi
rg -q 'LAKE OK' "$out/build.log"
log=$(sed -n 's/^LAKE OK .* log: //p' "$out/build.log" | tail -1)
test -s "$log"
rg -q 'Build completed successfully' "$log"
if rg -q '^error:|^✖' "$log"; then exit 1; fi
gates=/mnt/bigfiles/lean-coord-suna/teams/IG/tools
python3 "$gates/check-frozen.py" "$tree" --list > "$out/frozen.log"
python3 "$gates/leakcheck.py" "$tree" > "$out/leak.log"
python3 "$gates/dupcheck.py" "$tree" > "$out/dup.log"
# Prior supervisor's approved, equivalent whole audit. Its own exact-snapshot
# checks reject changed statements, missing rows and unreviewed dependencies.
LQ_LOCAL=1 /mnt/bigfiles/lean-coord-suna/codex-takeover/verification-20261217/ig/audit.sh "$tree" | tee "$out/audit.log"
test "$(git -C "$tree" rev-parse HEAD)" = "$sha"
"$board/snapshot-ledger.sh"
