from pathlib import Path
from collections import defaultdict,deque
import re,sys
d=Path(sys.argv[1])
targets=set((d/'targets.txt').read_text().splitlines())
new=set(targets)
mods={}
for p in Path('IGBlueprint').rglob('*.lean'):
    m=str(p)[:-5].replace('/','.')
    mods[m]=re.findall(r'^import\s+([^\s]+)',p.read_text(),re.M)
# Only changes to existing sources can affect already-built reverse dependencies.
reverse=defaultdict(set)
for m,imports in mods.items():
    for i in imports: reverse[i].add(m)
q=deque(m for m in new if m in mods)
affected=set(q)
while q:
    for n in reverse[q.popleft()]:
        if n not in affected:
            affected.add(n); q.append(n)
blocked={'IGBlueprint.CommonGate'}
q=deque(blocked)
while q:
    for n in reverse[q.popleft()]:
        if n not in blocked:
            blocked.add(n);q.append(n)
safe=sorted(affected-blocked)
(d/'reverse-dependency-targets.txt').write_text('\n'.join(safe)+'\n')
(d/'known-lexical-blocked-targets.txt').write_text('\n'.join(sorted(affected&blocked))+'\n')
rows=[]
for m in sorted(new-blocked):
    p=Path(m.replace('.','/')+'.lean')
    s=p.read_text()
    ns=re.findall(r'^namespace\s+(\S+)',s,re.M)
    assert len(ns)==1,(m,ns)
    for kind,name in re.findall(r'^(?:@\[[^\]]+\]\s*)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev)\s+([^\s(:{\[]+)',s,re.M):
        qualified=name[len('_root_.'):]  if name.startswith('_root_.') else ns[0]+'.'+name
        rows.append((m,qualified))
(d/'Axioms.tsv').write_text(''.join(f'{m}\t{n}\n' for m,n in rows))
(d/'Axioms.lean').write_text(''.join(f'import {m}\n' for m in sorted(set(m for m,_ in rows)))+'\n'+''.join(f'#print axioms {n}\n' for _,n in rows))
print(len(new),'changed targets;',len(safe),'safe reverse-dependency targets;',len(affected&blocked),'known lexical blocked;',len(rows),'public declarations')
