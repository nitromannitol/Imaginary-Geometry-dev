#!/usr/bin/env python3
"""Read-only graph/hash check of the exact prospective 27.5 sources."""
from collections import Counter
from pathlib import Path
import csv
import hashlib
import subprocess

board = Path(__file__).resolve().parent
lead = board.parent
repo = lead.parent.parent / "lead/lean"
manifest = list(csv.DictReader((board / "next-trial-preliminary.tsv").open(), delimiter="\t"))
by_module = {}
kind = {}
for path in (repo / "IGBlueprint").rglob("*.lean"):
    module = ".".join(path.relative_to(repo).with_suffix("").parts)
    by_module[module] = path
    kind[module] = "live-integration"
for row in csv.DictReader((lead / "post-q006-retry18/manifest.tsv").open(), delimiter="\t"):
    module = row["module"]
    by_module[module] = Path(row["file"])
    kind[module] = "exact-R18"
for row in manifest:
    module = row["module"]
    path = lead / row["board_path"]
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    assert digest == row["sha256"], (module, digest, row["sha256"])
    by_module[module] = path
    kind[module] = row["status"]

visited = {}
visiting = set()
def visit(module):
    if module in visited:
        return
    assert module not in visiting, f"Import cycle at {module}"
    path = by_module.get(module)
    assert path and path.is_file(), f"Missing local import {module}"
    visiting.add(module)
    payload = path.read_bytes()
    imports = [
        name for line in payload.decode().splitlines() if line.startswith("import ")
        for name in line.split()[1:] if name.startswith("IGBlueprint.")
    ]
    for name in imports:
        visit(name)
    visiting.remove(module)
    visited[module] = (path, hashlib.sha256(payload).hexdigest(), imports)

for row in manifest:
    visit(row["module"])
assert "IGBlueprint.S27Common" not in visited
assert len({row["module"] for row in manifest}) == len(manifest)
head = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
columns = ["module", "kind", "source", "sha256", "direct_local_imports"]
with (board / "prospective-closure.tsv").open("w") as f:
    writer = csv.writer(f, delimiter="\t", lineterminator="\n")
    writer.writerow(columns)
    for module, (path, digest, imports) in visited.items():
        writer.writerow([module, kind[module], str(path), digest, ",".join(imports)])
wanted = set(row["module"] for row in manifest)
depth = {}
for module, (_, _, imports) in visited.items():
    depth[module] = max((depth[d] for d in imports), default=0) + (1 if module in wanted else 0)
with (board / "prospective-topological.tsv").open("w") as f:
    writer = csv.writer(f, delimiter="\t", lineterminator="\n")
    writer.writerow(["module", "stage", "kind", "sha256", "prospective_dependencies"])
    for module, (_, digest, imports) in visited.items():
        if module in wanted:
            writer.writerow([module, depth[module], kind[module], digest,
                             ",".join(d for d in imports if d in wanted)])
print("HEAD", head)
print("Prospective sources", len(manifest), dict(Counter(row["status"] for row in manifest)))
print("Acyclic local source closure", len(visited), "S27Common excluded, zero missing imports")
print("This is a static graph and source-hash check. Actual Lean elaboration, imported probes and full integration verification are pending.")
