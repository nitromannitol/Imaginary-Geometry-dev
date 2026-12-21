#!/usr/bin/env bash
# Run only inside one admitted LQ --cmd slot, after exact snapshot preparation.
set -euo pipefail
board=$(cd "$(dirname "$0")" && pwd)
[[ -s "$board/HEAD" && -d "$board/olean/IGBlueprint" ]]
sha256sum -c "$board/sources.sha256"
base=$(lake env printenv LEAN_PATH)
lean_exe=$(elan which lean)
# All own-library artifacts are from the stable independent copy.
# Remove the live own-library path to prevent mixed-revision imports.
IFS=: read -r -a paths <<< "$base"
live=$(realpath .lake/build/lib/lean)
path="$board/olean"
for entry in "${paths[@]}"; do
  [[ -z "$entry" ]] && continue
  [[ $(realpath -m "$entry") = "$live" ]] && continue
  path="$path:$entry"
done
export LEAN_PATH="$path"
mkdir -p "$board/results"
ret=0
while IFS= read -r src; do
  name=$(basename "$src" .lean)
  if "$lean_exe" "$src" > "$board/results/$name.log" 2>&1; then
    printf '%s\tPASS\n' "$name" | tee -a "$board/results/status.tsv"
  else
    printf '%s\tFAIL\n' "$name" | tee -a "$board/results/status.tsv"
    ret=1
  fi
done < "$board/sources.txt"
exit "$ret"
