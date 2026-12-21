#!/usr/bin/env bash
set -euo pipefail
run=${1:?verification log directory}
mkdir -p "$run"
lake build IGBlueprint.S62Terminal IGBlueprint.S62Receiver IGBlueprint.S62Witness 2>&1 | tee "$run/build.log"
cat > "$run/RootProbe.lean" <<'LEAN'
import IGBlueprint.S62Terminal
#print axioms IGBlueprint.n62_4
open Lean in
run_cmd do
  let env ← Lean.getEnv
  let ns := env.allImportedModuleNames
  for n in [`IGBlueprint.Lib.N62_4RootCheck, `IGBlueprint.Lib.N62_4SharedSector,
    `IGBlueprint.Lib.N62_4EndChartGerm, `IGBlueprint.Lib.N62_4SelectedExteriorField,
    `IGBlueprint.Lib.N62_4TerminalFinish, `IGBlueprint.Lib.N62_4HeldChartEvent] do
    if ns.contains n then throwError "unexpected late 62.4 dependency {n}"
  let mut lines := #[]
  for i in [:env.header.modules.size] do
    let n := env.header.modules[i]!.module
    let deps := env.header.moduleData[i]!.imports.map (·.module.toString)
    lines := lines.push (n.toString ++ " " ++ String.intercalate " " deps.toList)
  IO.FS.writeFile "GRAPH_OUTPUT" (String.intercalate "\n" lines.toList)
  logInfo m!"compiled S62Terminal closure: {ns.size} modules"
LEAN
# The graph path is the exact same evidence directory as the build.
sed -i "s|GRAPH_OUTPUT|$(realpath "$run")/compiled-graph.txt|" "$run/RootProbe.lean"
lake env lean "$run/RootProbe.lean" 2>&1 | tee "$run/root-probe.log"
python3 - "$run" <<'PY'
import pathlib
import sys
run = pathlib.Path(sys.argv[1])
rows = dict((a[0], a[1:]) for a in
            (line.split() for line in (run / "compiled-graph.txt").read_text().splitlines()) if a)
root = "IGBlueprint.S62Terminal"
assert root in rows, "missing actual root module"
active = set()
visited = set()
def visit(name):
    assert name not in active, ("compiled import cycle", name)
    if name in visited:
        return
    assert name in rows, ("missing compiled import", name)
    active.add(name)
    for dep in rows[name]:
        visit(dep)
    active.remove(name)
    visited.add(name)
visit(root)
for name in ("ActualProbeCompare", "PoleGerm", "GermTransition", "ExteriorOrder",
             "SectorTransition", "SectorField", "CenteredExterior", "ProbeCapacity",
             "TerminalSelection", "FarMatchedRead", "ChartUniform", "HeldFarCarrier",
             "ComparisonCarrier", "ExteriorCollar"):
    assert "IGBlueprint.Lib.N62_4" + name in rows[root], ("missing direct root import", name)
print(f"Actual compiled root closure {len(visited)} modules, acyclic and complete.")
PY
