#!/usr/bin/env bash
set -uo pipefail
cd /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/neon3/lean

echo "=== SOURCE SHA256 ==="
sha256sum IGBlueprint/Lib/N25_1*.lean

echo "=== STAGE 1: BUILD 6 FOUNDATIONAL N25_1 MODULES ==="
lake build \
  IGBlueprint.Lib.N25_1Dichotomy \
  IGBlueprint.Lib.N25_1Grid \
  IGBlueprint.Lib.N25_1ZeroOnly \
  IGBlueprint.Lib.N25_1RecordMeas \
  IGBlueprint.Lib.N25_1MarkovGrid \
  IGBlueprint.Lib.N25_1PlaneMarkov
rc1=$?
echo "STAGE 1 rc=$rc1"

echo "=== STAGE 2: BUILD 4 DOWNSTREAM N25_1 MODULES ==="
lake build \
  IGBlueprint.Lib.N25_1GermLimit \
  IGBlueprint.Lib.N25_1LocalExits \
  IGBlueprint.Lib.N25_1Replay \
  IGBlueprint.Lib.N25_1Assembly
rc2=$?
echo "STAGE 2 rc=$rc2"

echo "=== STAGE 3: FULL PUBLIC-DECLARATION IMPORTED AXIOM MANIFEST ==="
probe_rc=0
for mod in \
  IGBlueprint.Lib.N25_1Dichotomy \
  IGBlueprint.Lib.N25_1Grid \
  IGBlueprint.Lib.N25_1ZeroOnly \
  IGBlueprint.Lib.N25_1RecordMeas \
  IGBlueprint.Lib.N25_1MarkovGrid \
  IGBlueprint.Lib.N25_1PlaneMarkov \
  IGBlueprint.Lib.N25_1GermLimit \
  IGBlueprint.Lib.N25_1LocalExits \
  IGBlueprint.Lib.N25_1Replay \
  IGBlueprint.Lib.N25_1Assembly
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

if [ "$rc1" -eq 0 ] && [ "$rc2" -eq 0 ] && [ "$probe_rc" -eq 0 ]; then
  exit 0
else
  exit 1
fi
