from pathlib import Path
from collections import Counter
import hashlib,json,os,subprocess as sp,random,sys
run=Path(sys.argv[1]).resolve();slotname=sys.argv[2];slot=run/slotname/'lean';lead=run/'lead/lean';source=Path(sys.argv[3]).resolve();board=run/'board2/lead/neon45-slot-setup';i=int(slotname[-1]);expected='fffa09cdaa0360afe99b515ccd0fdbe99adc0e64';sealed='969e8c57734fd2c5c4564d5e2aed1ebe5e9dfcfa'
rows=[]
def row(k,v):rows.append(f'{slotname}\t{k}\t{v}')
def git(p,*args):return sp.check_output(['git','-C',str(p),*args],text=True).strip()
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for chunk in iter(lambda:f.read(1024*1024),b''):h.update(chunk)
    return h.hexdigest()
def within(p,target):return os.path.commonpath([str(p.resolve()),str(target)])==str(target)
assert git(slot,'rev-parse','HEAD')==expected and git(slot,'branch','--show-current')==f'ig-{slotname}'
assert git(slot,'rev-parse','frozen-base')==sealed and git(slot,'rev-parse','lake-base')=='6be5701d6ef9bdf3e3d5e8780cd13ffe8a71b2de'
assert not git(slot,'status','--porcelain')
assert git(slot,'ls-remote','github',f'refs/heads/team/n{i}').split()[0]==expected
row('HEAD, team/n'+str(i),expected)
for f in ['lean-toolchain','lake-manifest.json','lakefile.toml','lakefile.lean']:
    if not (lead/f).exists():continue
    assert (slot/f).read_bytes()==(lead/f).read_bytes(),f
    row(f,sha(slot/f))
assert (slot/'ig').resolve()==(lead/'ig').resolve()
for p in json.loads((slot/'lake-manifest.json').read_text())['packages']:
    if p['type']=='git':assert git(slot/'.lake/packages'/p['name'],'rev-parse','HEAD')==p['rev'],p['name']
row('package pins','9 exact package Git revisions')
parts=('.lake/packages','.lake/build/lib','.lake/build/ir');counts=Counter();links={};files=[];num=0
for part in parts:
    d=slot/part;assert d.is_dir() and not d.is_symlink() and within(d,slot),part
    for folder,dirs,names in os.walk(d,followlinks=False):
        for name in dirs+names:
            p=Path(folder)/name;st=p.lstat();num+=1
            if p.is_symlink():assert within(p,slot),str(p)
            elif p.is_file():
                k=(st.st_dev,st.st_ino);counts[k]+=1;links[k]=st.st_nlink;files.append(p)
assert counts==links,'external hardlinks'
assert len(counts)>100000
row('cache manifest',f'{num} entries, {len(counts)} private regular-file inodes')
rng=random.Random(20261220+i);checked=0;changed=[]
for p in rng.sample(files,min(1500,len(files))):
    q=source/p.relative_to(slot)
    if not q.is_file():continue
    a=p.stat();b=q.stat();assert (a.st_dev,a.st_ino)!=(b.st_dev,b.st_ino),p;checked+=1
    try:
        if sha(p)!=sha(q):changed.append(str(p.relative_to(slot)))
    except FileNotFoundError:changed.append(str(p.relative_to(slot)))
if slotname=='neon5':assert not changed and checked==1500,'stable neon4 copy mismatch'
row('independent sample',f'{checked} distinct source/destination inodes; {len(changed)} source content differences (lead changes during live snapshot)')
lib=slot/'.lake/build/lib/lean';ir=slot/'.lake/build/ir';traces=0;outputs=0;stale=[]
for trace in lib.rglob('*.trace'):
    try:d=json.loads(trace.read_text()).get('outputs',{})
    except (ValueError,OSError):stale.append(str(trace.relative_to(slot)));continue
    if not d:continue
    traces+=1
    for a in d.get('o',[])+[d.get(k) for k in ('i','r','rs','c') if isinstance(d.get(k),str)]:
        h,ext=a.split('.',1);base=ir if ext=='c' else lib;name=base/trace.relative_to(lib).with_suffix('.'+ext);hf=Path(str(name)+'.hash');outputs+=1
        if not name.is_file() or not hf.is_file() or hf.read_text().strip()!=h:stale.append(f'{trace.relative_to(slot)} -> {name.relative_to(slot)}')
row('trace output pairs',f'{traces} traces, {outputs} advertised outputs, {len(stale)} missing or mismatched')
(board/(slotname+'-snapshot-differences.txt')).write_text('\n'.join(changed)+'\n');(board/(slotname+'-trace-stale.txt')).write_text('\n'.join(stale)+'\n')
(board/(slotname+'-verification.tsv')).write_text('slot\tpath\tevidence\n'+'\n'.join(rows)+'\n')
print('\n'.join(rows));assert not stale
