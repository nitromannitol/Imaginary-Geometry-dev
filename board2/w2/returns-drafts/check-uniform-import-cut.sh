#!/usr/bin/env bash
set -euo pipefail
run=${1:?verification log directory}
mkdir -p "$run"
modules=(GraphReference DiskLaunch ChartLaunch)
for module in "${modules[@]}"; do
  file="IGBlueprint/Lib/N62_4$module.lean"
  sha256sum "$file"
done > "$run/cut-source.sha256"
cat > "$run/expected.sha256" <<'HASHES'
e2074eef4e9bbfee1843fa5fa5550578c5b64042783b4c1a72df66268738dfa8  IGBlueprint/Lib/N62_4GraphReference.lean
cb6301a87f9585583817e99f99d59b0408408ab399b5290b0df69088be07b8e8  IGBlueprint/Lib/N62_4DiskLaunch.lean
10c88977f1f4e142466c1e00393c6247424a56163da0b473c70d992d8094fe1a  IGBlueprint/Lib/N62_4ChartLaunch.lean
HASHES
sha256sum -c "$run/expected.sha256"
# Every current direct consumer plus the completed Section 62 root.
mapfile -t direct < <(rg -l '^import IGBlueprint.Lib.N62_4(GraphReference|DiskLaunch|ChartLaunch)$' IGBlueprint | sort | sed 's|/|.|g;s|\.lean$||')
printf '%s\n' "${direct[@]}" > "$run/direct-consumers.txt"
lake build IGBlueprint.Lib.N62_4GraphReference IGBlueprint.Lib.N62_4DiskLaunch IGBlueprint.Lib.N62_4ChartLaunch \
  "${direct[@]}" IGBlueprint.S62Terminal IGBlueprint.S62Receiver IGBlueprint.S62Witness 2>&1 | tee "$run/build.log"
cat > "$run/CutProbe.lean" <<'LEAN'
import IGBlueprint.Lib.N62_4GraphReference
import IGBlueprint.Lib.N62_4DiskLaunch
import IGBlueprint.Lib.N62_4ChartLaunch
#print axioms IGBlueprint.Lib.N62_4.openingWord
#print axioms IGBlueprint.Lib.N62_4.measurable_openingWord
#print axioms IGBlueprint.Lib.N62_4.openingWord_ready
#print axioms IGBlueprint.Lib.N62_4.matches_opening_reference
#print axioms IGBlueprint.Lib.N62_4.diskLaunch
#print axioms IGBlueprint.Lib.N62_4.diskLaunch_coord
#print axioms IGBlueprint.Lib.N62_4.diskLaunch_valid
#print axioms IGBlueprint.Lib.N62_4.measurableSet_diskClear
#print axioms IGBlueprint.Lib.N62_4.ChartCodeGood
#print axioms IGBlueprint.Lib.N62_4.chart_code_geometry
#print axioms IGBlueprint.Lib.N62_4.chart_code_upper
#print axioms IGBlueprint.Lib.N62_4.actual_common_chart_launch
open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut lines := #[]
  for i in [:env.header.modules.size] do
    let n := env.header.modules[i]!.module
    let deps := env.header.moduleData[i]!.imports.map (·.module.toString)
    lines := lines.push (n.toString ++ " " ++ String.intercalate " " deps.toList)
  IO.FS.writeFile "GRAPH_OUTPUT" (String.intercalate "\n" lines.toList)
LEAN
sed -i "s|GRAPH_OUTPUT|$(realpath "$run")/compiled-graph.txt|" "$run/CutProbe.lean"
lake env lean "$run/CutProbe.lean" 2>&1 | tee "$run/cut-probe.log"
cat > "$run/RootProbe.lean" <<'LEAN'
import IGBlueprint.S62Terminal
#print axioms IGBlueprint.n62_4
LEAN
lake env lean "$run/RootProbe.lean" 2>&1 | tee "$run/root-probe.log"
python3 - "$run" <<'PY'
from pathlib import Path
import re, sys
run = Path(sys.argv[1])
graph = {a[0]: a[1:] for a in (line.split() for line in (run/'compiled-graph.txt').read_text().splitlines()) if a}
for suffix in ('GraphReference', 'DiskLaunch', 'ChartLaunch'):
    visited, active = set(), set()
    def dfs(name):
        assert name not in active, ('compiled cycle', name)
        if name in visited:
            return
        assert name in graph, ('missing compiled import', name)
        active.add(name)
        for dep in graph[name]:
            dfs(dep)
        active.remove(name)
        visited.add(name)
    root = 'IGBlueprint.Lib.N62_4' + suffix
    dfs(root)
    assert 'IGBlueprint.S28Returns' not in visited, ('late frozen dependency', root)
    print(root, len(visited), 'compiled acyclic closure, excludes S28Returns')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for file, count in [('cut-probe.log', 12), ('root-probe.log', 1)]:
    lines = (run/file).read_text().splitlines()
    rows = [line for line in lines if "depends on axioms:" in line or "does not depend on any axioms" in line]
    assert len(rows) == count, (file, len(rows), count)
    for line in rows:
        if 'depends on axioms:' in line:
            found = re.search(r'\[(.*?)\]', line)
            assert found and set(a.strip() for a in found.group(1).split(',')).issubset(allowed), line
PY
