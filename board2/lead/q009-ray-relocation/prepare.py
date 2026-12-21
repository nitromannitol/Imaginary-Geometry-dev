"""Copy the exact verified pre-relocation local closure to private objects."""
from pathlib import Path
import re,shutil,subprocess as sp
b=Path(__file__).resolve().parent
stable=b.parent/'post-q006-direct'/'olean'
ref=(stable.parent/'cache-HEAD').read_text().strip()
assert ref.startswith('7a982497'),ref
root=b/'sources'/'IGBlueprint';root.mkdir(parents=True,exist_ok=True)
target=b/'olean';assert not target.exists()
pending=['IGBlueprint.S22','IGBlueprint.Gauges'];seen=set()
while pending:
    m=pending.pop()
    if m in seen: continue
    seen.add(m)
    p=m.replace('.','/')+'.lean'
    text=sp.check_output(['git','show',f'{ref}:{p}'],text=True)
    pending.extend(re.findall(r'^import (IGBlueprint(?:\.\S+)?)',text,re.M))
count=0
for m in sorted(seen):
    p=Path(m.replace('.','/')); dest=target/p.parent;dest.mkdir(parents=True,exist_ok=True)
    ole=stable/p.with_suffix('.olean');assert ole.exists(),ole
    for f in ole.parent.glob(p.name+'.*'):
        if f.name.startswith(p.name+'.olean') or f.name.startswith(p.name+'.ilean'):
            to=dest/f.name;shutil.copy2(f,to)
            assert f.stat().st_size==to.stat().st_size and f.stat().st_ino!=to.stat().st_ino and to.stat().st_nlink==1
            count+=1
for m in ['S22','S22Data','Gauges']:
    shutil.copy2(b/(m+'.new.lean'),root/(m+'.lean'))
print('Verified prior',ref,'local original closure',len(seen),'modules',count,'independent artifacts.')
