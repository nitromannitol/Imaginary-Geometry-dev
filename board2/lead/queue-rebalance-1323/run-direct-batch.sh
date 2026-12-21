#!/usr/bin/env bash
set -uo pipefail
board=$(cd "$(dirname "$0")" && pwd)
runner="$board/../sixtyfirst-integration/stable-trial.sh"
sha256sum -c "$board/sources.sha256" || exit 1
mkdir -p "$board/results"
failed=0
while IFS= read -r source; do
  name=$(basename "$source" .lean)
  log="$board/results/$name.log"
  if bash "$runner" "$source" >"$log" 2>&1; then
    printf '%s\tPASS\n' "$source" | tee -a "$board/results/status.tsv"
  else
    printf '%s\tFAIL\n' "$source" | tee -a "$board/results/status.tsv"
    failed=1
  fi
done < "$board/sources.txt"
exit "$failed"
