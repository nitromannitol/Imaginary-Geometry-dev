"""Check every actual imported axiom record against its reviewed manifest."""
from pathlib import Path
import re
import sys

board = Path(__file__).resolve().parent
out = Path(sys.argv[1])
standard = {"propext", "Classical.choice", "Quot.sound"}
external = {"IGBlueprint.Lib.N14_3.pairLaw_bichord_flowing", "IGBlueprint.Lib.N14_3.n14_3_of_yu", "IGBlueprint.n14_3"}
record = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.S)
count = 0
for lane in ('w1','w2','w3','c1','c2','n1','lead'):
    expected = re.findall(r'^#print axioms (\S+)$', (board / f'Axioms-{lane}.lean').read_text(), re.M)
    log = (out / f'axioms-{lane}.log').read_text()
    assert not re.search(r'(?im)^error:|: error(?:\(|:)|PANIC|uncaught exception', log), lane
    actual = record.findall(log)
    assert [name for name, _ in actual] == expected, (lane, len(actual), len(expected))
    for name, axs in actual:
        axioms = {a.strip() for a in axs.split(',') if a.strip()}
        if lane == 'n1' and name in external:
            assert 'sorryAx' in axioms and axioms <= standard | {'sorryAx'}, (name,axioms)
        else:
            assert axioms <= standard, (name,axioms)
    count += len(actual)
    print(f'{lane}: {len(actual)} exact imported records PASS')
carriers = (out / 'axioms-n1-carriers.log').read_text().splitlines()
expected_carriers = {f'S {name} IGBlueprint.External.Yu.prop_2_1 IGBlueprint.External.Yu' for name in external}
assert set(line for line in carriers if line.startswith('S ')) == expected_carriers
assert len([line for line in carriers if line.startswith('S ')]) == len(expected_carriers)
print(f'Imported probes PASS: {count-len(external)} standard-only; {len(external)} exact sole Yu carriers.')
