#!/usr/bin/env bash
set -uo pipefail
board=$(realpath ../../board2/w2)
out="$board/joined-verification/$(date -u +%Y%m%d-%H%M%S)"
mkdir -p "$out"
modules=(JoinedCalibration)
prior=()
for name in "${prior[@]}" "${modules[@]}"; do
  path="IGBlueprint/Lib/N59_2$name.lean"
  sha256sum "$path" >> "$out/sources.sha256"
  {
    printf 'import IGBlueprint.Lib.N59_2%s\n' "$name"
    rg '^theorem [^ {(:]+' -o "$path" | sed 's/^theorem /#print axioms IGBlueprint.Lib.N59_2./'
  } > "$out/$name.lean"
done
run_probe() {
  local label=$1 input=$2 rc
  lake env lean "$input" > "$out/$label.log" 2>&1
  rc=$?
  printf '%s\t%s\n' "$label" "$rc" | tee -a "$out/results.tsv"
  rg '^error:|error:|depends on axioms:' "$out/$label.log" || true
}
for name in "${prior[@]}"; do
  run_probe "$name" "$out/$name.lean"
done
full=()
for name in "${modules[@]}"; do full+=("IGBlueprint.Lib.N59_2$name"); done
lake build "${full[@]}" > "$out/build.log" 2>&1
rc=$?
printf 'build\t%s\n' "$rc" | tee -a "$out/results.tsv"
rg '^(✔|⚠|✖).*N59_2|^error:' "$out/build.log" | tail -80 || true
for name in "${modules[@]}"; do
  if rg -q "(Built|Replayed) IGBlueprint.Lib.N59_2$name([[:space:]]|$)" "$out/build.log"; then
    run_probe "$name" "$out/$name.lean"
  fi
done
if [[ "$rc" = 0 ]]; then
  run_probe ExactRoot "$board/N59_2ExactRoot.lean"
fi
printf 'exact logs %s\n' "$out"
exit "$rc"
