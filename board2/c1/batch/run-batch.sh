#!/usr/bin/env bash
# C1 consolidated build + imported-audit ticket. Run only as:
#   LQ_LOCAL=1 bash /mnt/bigfiles/lean-coord-suna/teams/bin/lq --cmd <tree> bash <this script> <batch dir>
set -uo pipefail
dir="$(cd "${1:?batch dir}" && pwd)"
cd /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/claude1/lean
mkdir -p "$dir/results"; : > "$dir/results/status.tsv"
sha256sum -c "$dir/hashes.txt" > "$dir/results/hashes.log" 2>&1 || { echo "hashes	FAIL" >> "$dir/results/status.tsv"; exit 2; }
failed=0
run() {
  local name="$1"; shift
  if "$@" > "$dir/results/$name.log" 2>&1; then
    printf '%s\tPASS\n' "$name" | tee -a "$dir/results/status.tsv"
  else
    printf '%s\tFAIL\n' "$name" | tee -a "$dir/results/status.tsv"; failed=1; return 1
  fi
}
# diagnostic probes first (imports already built; independent declarations, failures only logged)
for pr in "$dir"/Probe*.lean; do [ -e "$pr" ] && run "$(basename "$pr" .lean)" lake env lean "$pr"; done
mapfile -t mods < "$dir/modules.txt"
targets=(); for m in "${mods[@]}"; do targets+=("IGBlueprint.Lib.$m"); done
if run ActualGroup lake build "${targets[@]}"; then
  for a in "$dir"/Audit*.lean; do run "$(basename "$a" .lean)" lake env lean "$a"; done
else
  ok=(); for m in "${mods[@]}"; do
    if grep -Eq "(Built|Replayed) IGBlueprint.Lib.$m( |$)" "$dir/results/ActualGroup.log"; then ok+=("$m"); fi
  done
  printf '%s\n' "${ok[@]}" > "$dir/results/successful.txt"
  if (( ${#ok[@]} )); then
    sub=(); for m in "${ok[@]}"; do sub+=("IGBlueprint.Lib.$m"); done
    if run VerifiedSubset lake build "${sub[@]}"; then
      # per-module audits whose every import built
      for a in "$dir"/Audit*.lean; do
        need=$(grep -oP '^import IGBlueprint\.Lib\.\K\S+' "$a")
        good=1; for n in $need; do
          if printf '%s\n' "${mods[@]}" | grep -qx "$n"; then printf '%s\n' "${ok[@]}" | grep -qx "$n" || good=0; fi
        done
        (( good )) && run "$(basename "$a" .lean)" lake env lean "$a"
      done
    fi
  fi
fi
exit "$failed"
