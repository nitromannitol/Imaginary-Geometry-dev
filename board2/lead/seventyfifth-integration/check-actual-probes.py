"""Check exact declaration names and axiom closures, in manifest order."""
from pathlib import Path
import re
import csv
import sys

board = Path(__file__).resolve().parent
out = Path(sys.argv[1])
standard = {"propext", "Classical.choice", "Quot.sound"}
record = re.compile(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
with (board / "conditional-probe-allow.tsv").open() as f:
    conditional = {r["declaration"] for r in csv.DictReader(f, delimiter="\t")}
total = 0
conditional_count = 0
for lane in ('w1', 'w2', 'w3', 'c1', 'c2', 'n1', 'n2', 'n3', 'n4', 'n5', 'lead'):
    expected = re.findall(r'^#print axioms (\S+)$', (board / f'Axioms-{lane}.lean').read_text(), re.M)
    log = (out / f'axioms-{lane}.log').read_text()
    assert not re.search(r'(?im)^error:|: error(?:\(|:)|PANIC|uncaught exception', log), lane
    actual = record.findall(log)
    assert [name for name, _ in actual] == expected, (lane, len(actual), len(expected))
    for name, axs in actual:
        axioms = {a.strip() for a in axs.split(',') if a.strip()}
        assert axioms <= (standard | ({"sorryAx"} if name in conditional else set())), (name, axioms)
        conditional_count += int("sorryAx" in axioms)
    total += len(actual)
    print(f'{lane}: {len(actual)} exact imported records PASS')
print(f'Imported axiom probes PASS: {total-conditional_count} standard-only, {conditional_count} awaiting exact inherited-carrier verification.')
