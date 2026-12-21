"""Check a stable copied cache against its recorded Lake trace outputs."""
from pathlib import Path
import hashlib
import json
import random
import sys

src=Path(sys.argv[1]).resolve()
dst=Path(sys.argv[2]).resolve()
groups=Path(sys.argv[3]) if len(sys.argv)>3 else None
selected=set(groups.read_text().splitlines()) if groups else None

def paths(root):
    for p in (root/'lib').rglob('*'):
        if p.is_file():
            yield p.relative_to(root)
    for p in (root/'ir').rglob('*'):
        if p.is_file() and (p.name.endswith('.c') or p.name.endswith('.c.hash')):
            yield p.relative_to(root)

def digest(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for data in iter(lambda:f.read(1024*1024),b''):
            h.update(data)
    return h.hexdigest()

files=sorted(p for p in paths(src) if selected is None or str(p) in selected)
assert files
for p in files:
    a,b=src/p,dst/p
    assert b.is_file() and not b.is_symlink(),p
    x,y=a.stat(),b.stat()
    assert x.st_size==y.st_size and (x.st_dev,x.st_ino)!=(y.st_dev,y.st_ino) and y.st_nlink==1,p
sample=random.Random(20261221).sample(files,min(2000,len(files)))
assert all(digest(src/p)==digest(dst/p) for p in sample)
traces=0
outputs=0
for p in files:
    if p.suffix!='.trace':
        continue
    d=json.loads((dst/p).read_text()).get('outputs',{})
    if not d:
        continue
    traces+=1
    for a in d.get('o',[])+[d.get(k) for k in ('i','r','rs','c') if isinstance(d.get(k),str)]:
        h,ext=a.split('.',1)
        mod=p.relative_to('lib/lean').with_suffix('.'+ext)
        out=Path('ir' if ext=='c' else 'lib/lean')/mod
        assert selected is None or str(out) in selected,(p,out)
        name=dst/out
        assert name.is_file() and Path(str(name)+'.hash').read_text().strip()==h,(p,name)
        outputs+=1
print(f'PASS {len(files)} private files, {len(sample)} exact content samples, {traces} traces, {outputs} trace outputs; zero mismatches, zero shared destination inodes.')
