#!/usr/bin/env bash
# Executed under one admitted LQ slot. Preserve exact inputs and per-file results.
set -uo pipefail
board=$(cd "$(dirname "$0")" && pwd)
sha256sum -c "$board/sources.sha256" || exit 1
mkdir -p "$board/results"
failed=0
while IFS= read -r source; do
  name=$(basename "$source" .lean)
  log="$board/results/$name.log"
  if lake env lean "$source" >"$log" 2>&1; then
    printf '%s\tPASS\n' "$source" | tee -a "$board/results/status.tsv"
  else
    printf '%s\tFAIL\n' "$source" | tee -a "$board/results/status.tsv"
    failed=1
  fi
done < "$board/sources.txt"
exit "$failed"
