from pathlib import Path
import hashlib,sys,re
b=Path(__file__).resolve().parent
context=sys.argv[1]
assert context in ('frozen','published')
root=b/context
reg=Path('/mnt/bigfiles/lean-coord-suna/codex-takeover/verification-20261217/ig')
base=set((reg/'audit-base.txt').read_text().splitlines())
exception='C IGBlueprint.QuantumBead.geometry def 4288557192 3111409427'
frozen_geometry='C IGBlueprint.QuantumBead.geometry def 4288557192 4128737848'
if context=='published':
    assert exception in (reg/'audit-defeq.txt').read_text().splitlines() and frozen_geometry in base
    base=(base-{frozen_geometry})|{exception}
expected_frozen={
    'combined':(75,'d9c6b2e0b34f139b91b99c54a98a9e8103b20696858cc6fcf695c50dfcef2503'),
    'IGBlueprint.S76QuantumData':(34,'fd03cb7172fde38064f9800957a4be5c784a775b9a358a6e17febd127174091b'),
    'IGBlueprint.S76Quantum':(41,'1a1f74247a51111cf048a098e7d5950a1608bcbdb9e01f07e3b02a4f2f313f96')}
expected_combined=expected_frozen['combined'][1] if context=='frozen' else '2e0dcd2a23b4ae5917771a86503b29b496d22fd9736306edca796a917f894962'
def digest(rs):return hashlib.sha256(('\n'.join(sorted(rs))+'\n').encode()).hexdigest()
dumps={};rows={}
for side in ['old','new']:
    text=(root/f'{side}-declarations.log').read_text()
    assert not re.search(r'error:|unknown constant',text)
    lines=text.splitlines();groups={}
    for line in lines:
        if line.startswith('OWNER '):
            _,module,row=line.split(' ',2);groups.setdefault(module,[]).append(row)
    dumps[side]='\n'.join(line for line in lines if not line.startswith('OWNER '))+'\n'
    rows[side]=[line for line in lines if line.startswith('C ')]
    assert len(rows[side])==len(set(rows[side]))==len(set(row.split()[1] for row in rows[side]))==75
    assert sorted(row for group in groups.values() for row in group)==sorted(rows[side])
    assert all(row in base for row in rows[side]), [row for row in rows[side] if row not in base]
    assert all(' AXIOM ' not in row for row in rows[side])
    assert digest(rows[side])==expected_combined
    if side=='old':assert list(groups)==['IGBlueprint.S76Quantum']
    else:assert {m:len(rs) for m,rs in groups.items()}=={'IGBlueprint.S76QuantumData':34,'IGBlueprint.S76Quantum':41}
    (root/f'{side}-rows.txt').write_text('\n'.join(rows[side])+'\n')
    (root/f'{side}-expressions.txt').write_text(dumps[side])
    for module,rs in sorted(groups.items()):
        normalized=[frozen_geometry if r==exception else r for r in rs]
        if side=='new':assert (len(rs),digest(normalized))==expected_frozen[module]
        print(context,side,module,len(rs),digest(rs))
assert rows['old']==rows['new'] and dumps['old']==dumps['new']
print(context,'exact identical elaborated names, kinds, types and values for 75 frozen declaration rows.')
print('expression SHA256',hashlib.sha256(dumps['new'].encode()).hexdigest())
