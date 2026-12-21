"""Exact Q017 module ownership, raw expression and umbrella comparison."""
from pathlib import Path
import hashlib
import re
import sys

board = Path(__file__).resolve().parent
mode = sys.argv[1]
assert mode in ('frozen','published')
root = board / mode
registry = board.parent / 'q012-local-opening/audit-base-candidate.txt'
assert hashlib.sha256(registry.read_bytes()).hexdigest() == '802057a454573a2f0213332c12db6481ee5872797465222714bbe5a6179a015e'
base = set(registry.read_text().splitlines())
roots = {r.split()[1] for r in base if r.startswith('A ')}
assert len(roots) == 367
expected_roots = sorted(f'ROOT {r.split()[1]} {r.split()[3]}' for r in base if r.startswith('C ') and r.split()[1] in roots)
assert len(expected_roots) == 367
if mode == 'published':
    for old,new in [
        ('C IGBlueprint.QuantumBead.geometry def 4288557192 4128737848',
         'C IGBlueprint.QuantumBead.geometry def 4288557192 3111409427'),
        ('C IGBlueprint.quantumWedge def 3038035170 2601743259',
         'C IGBlueprint.quantumWedge def 3038035170 4267276089')]:
        assert old in base
        base.remove(old)
        base.add(new)

# (row count, frozen digest, published digest).
groups = {
    'quantum': (75, 'd9c6b2e0b34f139b91b99c54a98a9e8103b20696858cc6fcf695c50dfcef2503', '2e0dcd2a23b4ae5917771a86503b29b496d22fd9736306edca796a917f894962'),
    'quantum-new': (74, 'ce316e9e7673c32abb870efa9fbd8d7448bcfdcb0d17e119553dcc93235c971b', '6eca2baf3dc2dbf204e13896b450ee03e6936e14167e459d56ab763676273d43'),
    'area': (1, 'e723a9840e9f704044c8b70fa479ec3c2b2c79d0411221249fdb18f927cc4595', 'e723a9840e9f704044c8b70fa479ec3c2b2c79d0411221249fdb18f927cc4595'),
    'welding': (40, '4596bb6a575cb68d75c7cae88334e130e140c6c71b3164510df242e08aef6902', 'dc338e574390ebe2ce0966d07c064ff3fd355de9fe2b7721ab1568d552e5690e'),
    'combined': (115, '914ac8fc3d813469ffcff8c2165927aaebd658a4714e155a7401cc2ef0dd1074', '10ae6ddbb2ae6ac26e7a384211bd5b9e576b6f2bf3955659f868a9083344dd14'),
    'owner-old': (115, '3480423c46335551b5745ac0b50f4253435a0928a114f88a34a5f45190ca0b06', 'cbb03f7a8838ca14602471efcd6c738230a9da92aed1f7417309986ec28abd33'),
    'owner-new': (115, 'd40f8f03160f33275b881937ac5898f3bc5d24a5d2590da8a7a59344f8e47f6d', 'c6a254c2a63e8a08c37ee51cf2277b7776eb85e963506635bd39b9656628c0e3')}
def digest(lines):
    return hashlib.sha256(('\n'.join(sorted(lines))+'\n').encode()).hexdigest()
def check(label, rows):
    number,fr,pub = groups[label]
    assert len(rows)==len(set(rows))==number,(label,len(rows))
    actual = digest(rows)
    assert actual==(fr if mode=='frozen' else pub),(label,actual)
    print(mode,label,number,actual)
full={}
for side in ('old','new'):
    text = (root / f'{side}-declarations.log').read_text()
    assert not re.search(r'error:|unknown constant', text)
    lines=text.splitlines()
    row=[x for x in lines if x.startswith('C ')]
    owners=[x for x in lines if x.startswith('OWNER ')]
    root_rows=[x for x in lines if x.startswith('ROOT ')]
    assert sorted(root_rows)==expected_roots, (side, set(root_rows)^set(expected_roots))
    assert len(row)==len({x.split()[1] for x in row})==115
    assert all(x in base and ' AXIOM ' not in x for x in row), [x for x in row if x not in base]
    assert sorted(x.split(' ',2)[2] for x in owners)==sorted(row)
    om={}
    for x in owners:
        _,module,c=x.split(' ',2)
        om.setdefault(module,[]).append(c)
    target={'IGBlueprint.S76Quantum', 'IGBlueprint.S76Welding'}
    if side=='new':
        target.add('IGBlueprint.S76QuantumArea')
    assert set(om)==target
    quantum=om['IGBlueprint.S76Quantum']
    area=om.get('IGBlueprint.S76QuantumArea',[])
    check('quantum',quantum+area)
    if side=='new':
        check('quantum-new',quantum)
        check('area',area)
        assert area==['C IGBlueprint.n76_1 thm 411996662 -']
    check('welding',om['IGBlueprint.S76Welding'])
    check('combined',row)
    check('owner-'+side,owners)
    expressions='\n'.join(x for x in lines if not x.startswith(('OWNER ','ROOT ')))+'\n'
    (root/f'{side}-expressions.txt').write_text(expressions)
    (root/f'{side}-rows.txt').write_text('\n'.join(sorted(row))+'\n')
    (root/f'{side}-owners.txt').write_text('\n'.join(sorted(owners))+'\n')
    (root/f'{side}-umbrella-roots.txt').write_text('\n'.join(sorted(root_rows))+'\n')
    full[side]=expressions
    print(mode,side,'367 exact umbrella roots; expression SHA256',hashlib.sha256(expressions.encode()).hexdigest())
assert full['old']==full['new'], 'Raw elaborated declaration expressions differ; hold and review exact diff.'
print(mode,'PASS 115 exact elaborated records, only n76_1 moved, 367 unchanged umbrella root types.')
