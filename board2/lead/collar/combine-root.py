from pathlib import Path
import re
b=Path('../../board2/lead/collar')
w=Path('../../sol2/lean')
prep=Path('../../board2/lead/fiftyeighth-integration/lead-sources')
parts=[]; imports=[]; visited=set()
special={'IGBlueprint.Lib.N4_1CanonicalPairGrid': b/'CanonicalPairGridTrial.lean',
         'IGBlueprint.Lib.N4_1CanonicalRecordGrid': b/'CanonicalRecordGridTrial.lean'}
def module(m):
    if m in visited:return
    visited.add(m)
    p=Path(m.replace('.','/')+'.lean')
    if p.exists() or not m.startswith('IGBlueprint.'):
        imports.append('import '+m)
        return
    candidate=prep/p.name
    if m in special: candidate=special[m]
    elif not candidate.exists(): candidate=w/p
    if not candidate.exists(): raise FileNotFoundError(candidate)
    s=candidate.read_text()
    for c in re.findall(r'^import\s+(\S+)',s,re.M):module(c)
    print(m,candidate)
    body='\n'.join(l for l in s.splitlines() if not l.startswith(('import ','#print axioms')))
    parts.append(body+'\nend\n')
s=(b/'RootAssemblyTrial.lean').read_text()
for c in re.findall(r'^import\s+(\S+)',s,re.M):module(c)
parts.append('\n'.join(l for l in s.splitlines() if not l.startswith('import ')))
(b/'RootFullCombinedTrial.lean').write_text('\n'.join(dict.fromkeys(imports))+'\n\n'+'\n'.join(parts))
