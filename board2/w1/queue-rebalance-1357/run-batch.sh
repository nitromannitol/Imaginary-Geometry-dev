#!/usr/bin/env bash
# One admitted LQ slot; every actual build and direct check gets its own log.
set -uo pipefail
board=$(cd "$(dirname "$0")" && pwd)
sha256sum -c "$board/sources.sha256" || exit 1
mkdir -p "$board/results"
failed=0
run() {
  local name=$1
  shift
  if "$@" >"$board/results/$name.log" 2>&1; then
    printf '%s\tPASS\n' "$name" | tee -a "$board/results/status.tsv"
    return 0
  else
    printf '%s\tFAIL\n' "$name" | tee -a "$board/results/status.tsv"
    failed=1
    return 1
  fi
}
run AuditStoppedMoments lake env lean "$board/AuditStoppedMoments.lean"
mapfile -t mods < "$board/actual-group.txt"
if run ActualGroup lake build "${mods[@]}"; then
  run AuditActualGroup lake env lean "$board/AuditActualGroup.lean"
else
  for mod in "${mods[@]}"; do
    run "Build-${mod##*.}" lake build "$mod"
  done
  run AuditActualGroup lake env lean "$board/AuditActualGroup.lean"
fi
while IFS= read -r name; do
  if run "Build-$name" lake build "IGBlueprint.Lib.N22_1$name"; then
    run "Audit$name" lake env lean "$board/Audit$name.lean"
  fi
done < "$board/repair-modules.txt"
while IFS= read -r source; do
  run "$(basename "$source" .lean)" lake env lean "$source"
done < "$board/sources.txt"
exit "$failed"
