"""Assemble the exact frozen root from independently verified local proofs.

Run only after RootCheck and all its imports have passed actual Lean and
standard-only axiom checks. This writes the board candidate, not live source.
"""
from pathlib import Path
import re

source = Path("IGBlueprint")
draft = Path(__file__).resolve().parent
original = (source / "S62Terminal.lean").read_text()
assert original.count("\n  sorry\n") == 1
names = ["EndChartGerm", "SelectedExteriorField", "TerminalFinish",
         "HeldChartEvent", "SharedSector"]
local_proofs = []
for name in names:
    content = (source / "Lib" / f"N62_4{name}.lean").read_text()
    for match in re.finditer(r"^theorem ", content, re.M):
        start = match.start()
        following = re.search(r"^(/\*\*|end IGBlueprint\.Lib\.N62_4)",
                              content[match.end():], re.M)
        end = match.end() + following.start() if following else len(content)
        declaration = content[start:end].rstrip().replace("theorem ", "have ", 1)
        local_proofs.append(
            "  open IGBlueprint.Lib IGBlueprint.Lib.N62_4 "
            "IGBlueprint.Lib.N62_4ChartLaw Metric Complex QuantumZipper (H Hbar) in\n"
            "  open scoped ComplexConjugate ComplexOrder in\n"
            + "\n".join("  " + line if line else "" for line in declaration.splitlines())
        )
root = (source / "Lib" / "N62_4RootCheck.lean").read_text()
body = root.split(":= by\n", 1)[1].rsplit("\nend IGBlueprint.Lib.N62_4", 1)[0]
body = "\n".join("  " + line if line else "" for line in body.splitlines())
imports = [
    "ActualProbeCompare", "PoleGerm", "GermTransition", "ExteriorOrder",
    "SectorTransition", "SectorField", "CenteredExterior", "ProbeCapacity",
    "TerminalSelection", "FarMatchedRead", "ChartUniform", "HeldFarCarrier",
    "ComparisonCarrier", "ExteriorCollar",
]
new = original.replace(
    "import IGBlueprint.S60Shore\n",
    "import IGBlueprint.S60Shore\n"
    + "\n".join("import IGBlueprint.Lib.N62_4" + name for name in imports)
    + "\nimport IGBlueprint.S04Local\n",
)
new = new.replace(
    "  sorry\n",
    "\n".join(local_proofs)
    + "\n  open IGBlueprint.Lib IGBlueprint.Lib.N62_4 in\n  exact by\n"
    + body + "\n",
)
assert "  sorry\n" not in new
(draft / "S62Terminal-proof.lean").write_text(new)
print(f"Prepared {len(local_proofs)} local proofs, {len(new.splitlines())} lines.")
