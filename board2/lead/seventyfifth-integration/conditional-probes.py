"""Independently verify the exact inherited sorry carriers of reviewed conditional proofs.
The unchanged whole-blueprint audit remains mandatory after the full build.
"""
from pathlib import Path
import collections
import csv
import re
import sys

board = Path(__file__).resolve().parent
with (board / 'conditional-probe-allow.tsv').open() as f:
    rows = list(csv.DictReader(f, delimiter='\t'))
assert len(rows) == len({r['declaration'] for r in rows})
with (board.parent / 'conditional-register.tsv').open() as f:
    register = {r['node']: set(r['allowed_carriers'].split()) for r in csv.DictReader(f, delimiter='\t')}
for r in rows:
    assert r['root_node'] in register
    assert set(r['allowed_carriers'].split()) <= register[r['root_node']]
    assert re.fullmatch(r'[\w.]+', r['declaration']) and re.fullmatch(r'[\w.]+', r['module'])
if sys.argv[1] == 'prepare':
    # Reuse the actual independent auditor's carrier traversal verbatim in
    # this additional explicit-declaration query. Do not change the auditor.
    audit = Path('/mnt/bigfiles/lean-coord-suna/codex-takeover/verification-20261217/ig/ParallelAudit.lean').read_text()
    traversal = audit[audit.index('open Lean Elab Command'):audit.index('#eval show CommandElabM Unit')]
    imports = '\n'.join('import '+m for m in dict.fromkeys(r['module'] for r in rows))
    names = ', '.join('``'+r['declaration'] for r in rows)
    query = f'''#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames.map auditOwn
  for n in (#[{names}] : Array Name) do
    let axs ← collectAxioms n
    IO.println s!"P {{n}} {{\",\".intercalate (axs.map toString |>.qsort (· < ·)).toList}}"
    if axs.contains ``sorryAx then
      for c in sorryCarriers env mods n do
        IO.println s!"S {{n}} {{c}}"
'''
    (board / 'ConditionalCarriers.lean').write_text(imports+'\n\n'+traversal+query)
else:
    log = Path(sys.argv[2]).read_text()
    assert not re.search(r'(?im)^error:|: error(?:\(|:)|PANIC|uncaught exception', log)
    axioms = {}
    carriers = collections.defaultdict(set)
    for line in log.splitlines():
        if line.startswith('P '):
            _, name, *ax = line.split()
            assert name not in axioms
            axioms[name] = set(ax[0].split(',')) if ax else set()
        elif line.startswith('S '):
            _, name, carrier = line.split()
            carriers[name].add(carrier)
    assert set(axioms) == {r['declaration'] for r in rows}
    assert set(carriers) <= set(axioms)
    for r in rows:
        name = r['declaration']
        assert axioms[name] <= {'propext','Classical.choice','Quot.sound','sorryAx'}
        actual = carriers[name]
        assert bool(actual) == ('sorryAx' in axioms[name])
        assert name not in actual and actual <= set(r['allowed_carriers'].split()), (name, actual)
    print(f'Conditional carrier check PASS, {len(rows)} exact declarations.')
