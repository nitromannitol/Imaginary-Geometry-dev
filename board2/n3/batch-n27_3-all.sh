#!/usr/bin/env bash
set -uo pipefail
cd /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/neon3/lean

echo "=== SOURCE SHA256 ==="
sha256sum IGBlueprint/Lib/N27_3*.lean

echo "=== STAGE 1: BUILD CORE Q016/27.5-SHARED MODULES (BELOW S27Common & S27Arrival) ==="
lake build \
  IGBlueprint.Lib.N27_3PassageGeom \
  IGBlueprint.Lib.N27_3Flattening \
  IGBlueprint.Lib.N27_3GateAlgebra \
  IGBlueprint.Lib.N27_3GatePairRule
rc1=$?
echo "STAGE 1 rc=$rc1"

echo "=== STAGE 2: BUILD INTERMEDIATE N27_3 MODULES ==="
lake build \
  IGBlueprint.Lib.N27_3ShortHelpers \
  IGBlueprint.Lib.N27_3PairRule \
  IGBlueprint.Lib.N27_3Assembly \
  IGBlueprint.Lib.N27_3Realization \
  IGBlueprint.Lib.N27_3Bridge \
  IGBlueprint.Lib.N27_3CorridorChart \
  IGBlueprint.Lib.N27_3PairRealize \
  IGBlueprint.Lib.N27_3GateAllRegimes \
  IGBlueprint.Lib.N27_3BankOpening \
  IGBlueprint.Lib.N27_3CrossSide \
  IGBlueprint.Lib.N27_3GateComplete
rc2=$?
echo "STAGE 2 rc=$rc2"

echo "=== STAGE 3: BUILD TOP-LEVEL N27_3 GEOMETRY, FIBER, LAUNCH, AND CAPSTONE MODULES ==="
lake build \
  IGBlueprint.Lib.N27_3LocalGraph \
  IGBlueprint.Lib.N27_3BallChart \
  IGBlueprint.Lib.N27_3Persistence \
  IGBlueprint.Lib.N27_3PocketChart \
  IGBlueprint.Lib.N27_3Regime4 \
  IGBlueprint.Lib.N27_3FiberLaw \
  IGBlueprint.Lib.N27_3BankHeights \
  IGBlueprint.Lib.N27_3ChartLaunch \
  IGBlueprint.Lib.N27_3PlaneStop \
  IGBlueprint.Lib.N27_3PersistenceComplete \
  IGBlueprint.Lib.N27_3FirstContactComplete \
  IGBlueprint.Lib.N27_3Complete
rc3=$?
echo "STAGE 3 rc=$rc3"

echo "=== STAGE 4: FULL PUBLIC-DECLARATION IMPORTED AXIOM MANIFEST ==="
probe_rc=0
for mod in \
  IGBlueprint.Lib.N27_3PassageGeom \
  IGBlueprint.Lib.N27_3Flattening \
  IGBlueprint.Lib.N27_3GateAlgebra \
  IGBlueprint.Lib.N27_3GatePairRule \
  IGBlueprint.Lib.N27_3ShortHelpers \
  IGBlueprint.Lib.N27_3PairRule \
  IGBlueprint.Lib.N27_3Assembly \
  IGBlueprint.Lib.N27_3Realization \
  IGBlueprint.Lib.N27_3Bridge \
  IGBlueprint.Lib.N27_3CorridorChart \
  IGBlueprint.Lib.N27_3PairRealize \
  IGBlueprint.Lib.N27_3GateAllRegimes \
  IGBlueprint.Lib.N27_3BankOpening \
  IGBlueprint.Lib.N27_3CrossSide \
  IGBlueprint.Lib.N27_3GateComplete \
  IGBlueprint.Lib.N27_3LocalGraph \
  IGBlueprint.Lib.N27_3BallChart \
  IGBlueprint.Lib.N27_3Persistence \
  IGBlueprint.Lib.N27_3PocketChart \
  IGBlueprint.Lib.N27_3Regime4 \
  IGBlueprint.Lib.N27_3FiberLaw \
  IGBlueprint.Lib.N27_3BankHeights \
  IGBlueprint.Lib.N27_3ChartLaunch \
  IGBlueprint.Lib.N27_3PlaneStop \
  IGBlueprint.Lib.N27_3PersistenceComplete \
  IGBlueprint.Lib.N27_3FirstContactComplete \
  IGBlueprint.Lib.N27_3Complete
do
  rel="${mod//./\/}"
  olean=".lake/build/lib/lean/${rel}.olean"
  src="${rel}.lean"
  if [ -f "$olean" ]; then
    echo "--- FULL PROBE $mod ---"
    python3 - "$mod" "$src" <<'PY' | lake env lean --stdin
import re, sys
mod, src = sys.argv[1], sys.argv[2]
print(f"import {mod}")
ns = ""
decls = []
for line in open(src):
    m_ns = re.match(r'^namespace\s+([A-Za-z0-9_.]+)', line)
    if m_ns:
        ns = m_ns.group(1)
        continue
    m_end = re.match(r'^end\s+([A-Za-z0-9_.]+)', line)
    if m_end and m_end.group(1) == ns:
        ns = ""
        continue
    m_d = re.match(r'^(?:@\[[^\]]+\]\s+)*(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\s+([A-Za-z0-9_.\']+)', line)
    if m_d:
        name = m_d.group(1)
        full = f"{ns}.{name}" if ns else name
        decls.append(full)
for d in decls:
    print(f"#print axioms {d}")
PY
    prc=$?
    echo "PROBE $mod rc=$prc"
    if [ "$prc" -ne 0 ]; then probe_rc=1; fi
  else
    echo "--- SKIP PROBE $mod (not built) ---"
  fi
done

if [ "$rc1" -eq 0 ] && [ "$rc2" -eq 0 ] && [ "$rc3" -eq 0 ] && [ "$probe_rc" -eq 0 ]; then
  exit 0
else
  exit 1
fi
