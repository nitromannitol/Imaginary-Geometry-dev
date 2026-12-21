#!/usr/bin/env bash
set -uo pipefail
cd /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/neon3/lean

echo "=== SOURCE SHA256 ==="
sha256sum IGBlueprint/S25Germ.lean IGBlueprint/Lib/N25_1*.lean

echo "=== STAGE 1: BUILD IGBlueprint.S25Germ AND ALL 5 DIRECT CONSUMERS ==="
lake build \
  IGBlueprint.S25Germ \
  IGBlueprint.Lib.N30_2Ker \
  IGBlueprint.Lib.N30_2GridClearance \
  IGBlueprint.S26Counterexample \
  IGBlueprint.S30Access \
  IGBlueprint.S40Programs
rc1=$?
echo "STAGE 1 rc=$rc1"

echo "=== STAGE 2: FULL PUBLIC-DECL AXIOM MANIFEST AND SORRY-CARRIER PROBE ON IGBlueprint.S25Germ ==="
if [ "$rc1" -eq 0 ]; then
  lake env lean --stdin <<'EOF'
import IGBlueprint.S25Germ
import Lean

#print axioms IGBlueprint.gridSquare
#print axioms IGBlueprint.grid
#print axioms IGBlueprint.germPatch
#print axioms IGBlueprint.germ
#print axioms IGBlueprint.TrivialAt
#print axioms IGBlueprint.GermMean
#print axioms IGBlueprint.SurveyKernel
#print axioms IGBlueprint.n25_1

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let mut visited : NameHashSet := {}
  let mut queue : Array Name := #[`IGBlueprint.n25_1]
  let mut carriers : Array Name := #[]
  while !queue.isEmpty do
    let n := queue.back!
    queue := queue.pop
    if visited.contains n then continue
    visited := visited.insert n
    if let some info := env.find? n then
      if let some val := info.value? then
        let used := val.getUsedConstants
        if used.contains `sorryAx then
          carriers := carriers.push n
        for c in used do
          if !visited.contains c then
            queue := queue.push c
  IO.println s!"SORRY_CARRIERS: {carriers.toList}"
EOF
  rc2=$?
else
  rc2=1
fi
echo "STAGE 2 rc=$rc2"

if [ "$rc1" -eq 0 ] && [ "$rc2" -eq 0 ]; then
  exit 0
else
  exit 1
fi
