from pathlib import Path
import re,sys
b=Path(__file__).resolve().parent
root=Path(sys.argv[1]).resolve()
applied=len(sys.argv)>2 and sys.argv[2]=='--applied'
mods={p.relative_to(root).as_posix()[:-5].replace('/','.'):p.read_text() for p in (root/'IGBlueprint').rglob('*.lean')}
mods['IGBlueprint']=(root/'IGBlueprint.lean').read_text()
for m in ['S22','S22Data','Gauges']:
    if applied:assert mods['IGBlueprint.'+m]==(b/(m+'.new.lean')).read_text()
    else:mods['IGBlueprint.'+m]=(b/(m+'.new.lean')).read_text()
changes=['N24_5H','N24_5Ray','N22_1AbsoluteGraph','N22_1LocalGraphUnique','N22_1RootAssembly']
for m in changes:
    name='IGBlueprint.Lib.'+m
    if applied:assert 'import IGBlueprint.S22\n' not in mods[name] and mods[name].count('import IGBlueprint.S22Data\n')==1,name
    else:
        assert mods[name].count('import IGBlueprint.S22\n')==1,name
        mods[name]=mods[name].replace('import IGBlueprint.S22\n','import IGBlueprint.S22Data\n')
imports={m:re.findall(r'^import (IGBlueprint(?:\.\S+)?)',s,re.M) for m,s in mods.items()}
seen=set();visiting=set()
def visit(m):
    if m in seen:return
    assert m not in visiting,m
    visiting.add(m)
    for d in imports[m]: assert d in mods,(m,d);visit(d)
    visiting.remove(m);seen.add(m)
for m in mods:visit(m)
seen.clear();visiting.clear()
targets=['IGBlueprint.'+'Gauges']+['IGBlueprint.Lib.'+m for m in changes]
if 'IGBlueprint.Lib.N22_1FullLocalUnique' in mods:targets.append('IGBlueprint.Lib.N22_1FullLocalUnique')
for m in targets:visit(m)
assert 'IGBlueprint.S22' not in seen
assert all(not re.search(r'\bn22_1\b',mods[m]) for m in seen),[m for m in seen if re.search(r'\bn22_1\b',mods[m])]
print(root,':',len(mods),'acyclic modules; relocated proof closure',len(seen),'modules, no S22 or n22_1 dependency.')
