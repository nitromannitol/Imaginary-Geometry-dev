#!/usr/bin/env bash
set -uo pipefail
run=${1:?verification log directory}
mkdir -p "$run"
modules=(ActualProbeCompare ActualStoppedExtension BufferedFieldCharts BufferedLaunch CapacitySubprefix CenteredExterior ComparisonCarrier FarMatchedRead GroundedStoppedWindow InitialExtension InitialPiece MatchedAccess NearLandingBall PrefixOrder RestartRetainedPair RestartSuffix RetainedRestartPiece RetainedSpan RootCheck SelectedExteriorField SharedSector ShiftedMatching StoppedAnchor StoppedClosed StoppedExtension StoppedMarkClear StoppedNormalize)
targets=()
for module in "${modules[@]}"; do
  targets+=("IGBlueprint.Lib.N62_4$module")
done
lake build "${targets[@]}" 2>&1 | tee "$run/build.log"
rc=${PIPESTATUS[0]}
for module in "${modules[@]}"; do
  name="IGBlueprint.Lib.N62_4$module"
  file="IGBlueprint/Lib/N62_4$module.lean"
  probe="$run/$module.lean"
  if [[ "$rc" != 0 ]]; then
    # Verify each candidate object against its current source and dependencies.
    if rg -q "^error: ${file}:" "$run/build.log" || [[ ! -f ".lake/build/lib/lean/${file%.lean}.olean" ]]; then
      continue
    fi
    lake build "$name" > "$run/$module-build.log" 2>&1 || continue
  fi
  printf 'import %s\n' "$name" > "$probe"
  rg '^(theorem|def|noncomputable def|abbrev|noncomputable abbrev|lemma) [A-Za-z_0-9]+' "$file" | sed -E 's/^(theorem|def|noncomputable def|abbrev|noncomputable abbrev|lemma) ([A-Za-z_0-9]+).*/#print axioms IGBlueprint.Lib.N62_4.\2/' >> "$probe"
  lake env lean "$probe" > "$run/$module.log" 2>&1 || rc=1
done
exit "$rc"
