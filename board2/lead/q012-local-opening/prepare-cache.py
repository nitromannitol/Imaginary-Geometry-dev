from pathlib import Path
import re, shutil, subprocess as sp, hashlib
b=Path(__file__).resolve().parent
root=Path.cwd()
assert sp.check_output(['git','rev-parse','HEAD'],text=True).strip()=='534eea0925c38413326b4882d32c1fc6736ecf3d'
assert not sp.check_output(['git','status','--porcelain'],text=True).strip()
assert not (b/'olean').exists()
base=root/'.lake/build/lib/lean'
pending=['IGBlueprint.S25Interior']; seen=set()
while pending:
    m=pending.pop()
    if m in seen: continue
    seen.add(m)
    p=root/(m.replace('.','/')+'.lean')
    pending.extend(re.findall(r'^import (IGBlueprint(?:\.\S+)?)',p.read_text(),re.M))
count=0;total=0
for m in sorted(seen-{'IGBlueprint.S25Interior'}):
    for ext in ['.olean','.olean.private','.olean.server','.ilean']:
        p=Path(m.replace('.','/')+ext);src=base/p
        if not src.exists():
            assert ext!='.olean',src
            continue
        dst=b/'olean'/p;dst.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(src,dst)
        assert src.stat().st_ino!=dst.stat().st_ino and dst.stat().st_nlink==1
        assert hashlib.sha256(src.read_bytes()).digest()==hashlib.sha256(dst.read_bytes()).digest()
        count+=1;total+=dst.stat().st_size
print('Exact published dependency closure',len(seen)-1,'modules',count,'independent artifacts',total,'bytes; per-file hashes verified.')
