#!/usr/bin/env bash
set -uo pipefail
board="$(cd "$(dirname "$0")" && pwd)"
cd /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/sol1/lean
sha256sum -c "$board/hashes.txt" > "$board/results/hashes.log" || exit 2
failed=0
run() {
  local name="$1"
  shift
  if "$@" > "$board/results/$name.log" 2>&1; then
    printf '%s\tPASS\n' "$name" | tee -a "$board/results/status.tsv"
  else
    printf '%s\tFAIL\n' "$name" | tee -a "$board/results/status.tsv"
    failed=1
    return 1
  fi
}
mapfile -t mods < "$board/modules.txt"
targets=()
for mod in "${mods[@]}"; do targets+=("IGBlueprint.Lib.$mod"); done
if run ActualGroup lake build "${targets[@]}"; then
  for mod in "${mods[@]}"; do
    run "Audit-$mod" lake env lean "$board/Audit$mod.lean"
  done
else
  for mod in "${mods[@]}"; do
    if run "Build-$mod" lake build "IGBlueprint.Lib.$mod"; then
      run "Audit-$mod" lake env lean "$board/Audit$mod.lean"
    fi
  done
fi
while IFS= read -r source; do
  run "$(basename "$source" .lean)" lake env lean "$source"
done < "$board/sources.txt"
exit "$failed"
