"""Check completeness and classification against the raw 367-node audit."""
from collections import Counter, defaultdict
import csv
from pathlib import Path
import sys

root = Path(sys.argv[1])
with (root / "nodes.tsv").open() as source:
    rows = list(csv.DictReader(source, delimiter="\t"))
assert len(rows) == len({r["node"] for r in rows}) == 367
axioms = {}
carriers = defaultdict(set)
for line in (root / "audit.txt").read_text().splitlines():
    fields = line.split()
    if fields[0] == "A":
        assert len(fields) in (2, 3) and fields[1] not in axioms
        axioms[fields[1]] = set(fields[2].split(",")) if len(fields) == 3 else set()
    elif fields[0] == "S":
        assert len(fields) == 4
        carriers[fields[1]].add(fields[2])
    elif fields[0] == "C":
        assert len(fields) == 5 and fields[2] != "AXIOM"
assert set(axioms) == {r["declaration"] for r in rows}
standard = {"propext", "Classical.choice", "Quot.sound"}
assert all(a <= standard | {"sorryAx"} for a in axioms.values())
assert set(carriers) == {n for n, a in axioms.items() if "sorryAx" in a}
for row in rows:
    name = row["declaration"]
    assert (row["audit"] == "strict") == (axioms[name] <= standard)
    assert set(row["open_carriers"].split()) == carriers[name]
    if row["audit"] == "modulo":
        assert carriers[name] == set(row["reviewed_externals"].split())
    assert row["audit"] in {"strict", "modulo", "open"}
print("Verified ledger", dict(Counter(r["audit"] for r in rows)))
