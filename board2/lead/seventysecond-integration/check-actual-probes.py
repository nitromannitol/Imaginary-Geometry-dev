"""Check exact declaration names and axiom closures, in manifest order."""
from pathlib import Path
import re
import sys

board = Path(__file__).resolve().parent
out = Path(sys.argv[1])
standard = {"propext", "Classical.choice", "Quot.sound"}
record = re.compile(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
total = 0
for lane in ('w1', 'w2', 'w3', 'c1', 'c2', 'n1', 'lead'):
    expected = re.findall(r'^#print axioms (\S+)$', (board / f'Axioms-{lane}.lean').read_text(), re.M)
    log = (out / f'axioms-{lane}.log').read_text()
    assert not re.search(r'(?im)^error:|: error(?:\(|:)|PANIC|uncaught exception', log), lane
    actual = record.findall(log)
    assert [name for name, _ in actual] == expected, (lane, len(actual), len(expected))
    for name, axs in actual:
        axioms = {a.strip() for a in axs.split(',') if a.strip()}
        assert axioms <= standard, (name, axioms)
    total += len(actual)
    print(f'{lane}: {len(actual)} exact imported records PASS')
print(f'Imported probes PASS: {total} standard-only.')
