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
qualified() {
  if [[ "$1" == S22 ]]; then printf "%s" IGBlueprint.S22; else printf "%s" "IGBlueprint.Lib.$1"; fi
}
targets=()
for mod in "${mods[@]}"; do targets+=("$(qualified "$mod")"); done
if run ActualGroup lake build "${targets[@]}"; then
  for mod in "${mods[@]}"; do
    if [[ -f "$board/Audit$mod.lean" ]]; then run "Audit-$mod" lake env lean "$board/Audit$mod.lean"; fi
  done
else
  successful=()
  for mod in "${mods[@]}"; do
    if rg -q "(Built|Replayed) $(qualified "$mod")( |$)" "$board/results/ActualGroup.log"; then
      successful+=("$mod")
    fi
  done
  if (( ${#successful[@]} )); then
    subset=()
    for mod in "${successful[@]}"; do subset+=("$(qualified "$mod")"); done
    if run VerifiedSubset lake build "${subset[@]}"; then
      for mod in "${successful[@]}"; do
        if [[ -f "$board/Audit$mod.lean" ]]; then run "Audit-$mod" lake env lean "$board/Audit$mod.lean"; fi
      done
    fi
  fi
fi
while IFS= read -r source; do
  run "$(basename "$source" .lean)" lake env lean "$source"
done < "$board/sources.txt"
exit "$failed"
