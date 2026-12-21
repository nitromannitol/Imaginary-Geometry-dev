from pathlib import Path
from collections import Counter
import hashlib, json, os, subprocess, random, sys

run = Path(sys.argv[1]).resolve()
lead = run / 'lead/lean'
slot = run / 'neon1/lean'
board = run / 'board2/lead/neon-slot-setup'
expected = '766bdf63a748efc2cee613c0ded50244c344c8b1'
rows = []
def git(tree, *args):
    return subprocess.check_output(['git','-C',str(tree),*args], text=True).strip()
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def within(p, target):
    return os.path.commonpath([str(p.resolve()),str(target)]) == str(target)
assert git(slot,'rev-parse','HEAD') == expected
assert git(slot,'branch','--show-current') == 'ig-neon1'
assert git(slot,'rev-parse','frozen-base') == '472f0b54df88b525b9dabe0752b5a892b3efcfd8'
assert git(slot,'rev-parse','lake-base') == '6be5701d6ef9bdf3e3d5e8780cd13ffe8a71b2de'
assert git(slot,'status','--porcelain') == ''
assert git(slot,'ls-remote','--heads','github','refs/heads/team/n1').split()[0] == expected
rows.append(f'neon1\tHEAD, team/n1\t{expected}')
for f in ['lean-toolchain','lake-manifest.json','lakefile.toml','lakefile.lean']:
    if not (lead/f).exists(): continue
    assert (slot/f).read_bytes() == (lead/f).read_bytes(), f
    rows.append(f'neon1\t{f}\t{sha(slot/f)}')
assert (slot/'ig').resolve() == (lead/'ig').resolve()
parts = ('.lake/packages','.lake/build/lib','.lake/build/ir')
counts = Counter()
links = {}
num_entries = 0
files = []
for part in parts:
    d = slot/part
    assert d.is_dir() and not d.is_symlink() and within(d,slot), part
    for folder, dirs, names in os.walk(d, followlinks=False):
        for name in dirs+names:
            p=Path(folder)/name; st=p.lstat(); num_entries+=1
            if p.is_symlink():
                assert within(p,slot), str(p)
            elif p.is_file():
                k=(st.st_dev,st.st_ino); counts[k]+=1;links[k]=st.st_nlink;files.append(p)
assert counts == links, 'external hard links in cache'
assert len(counts)>100000
rows.append(f'neon1\tcache_manifest\t{num_entries} entries, {len(counts)} private regular-file inodes')
# A random sample and the specifically used kernel paths substantiate the independent copy.
rng=random.Random(20261220)
checked=0; changed=[]
for p in rng.sample(files,min(1500,len(files))):
    q=lead/p.relative_to(slot)
    if not q.is_file(): continue
    a=p.stat(); b=q.stat()
    assert (a.st_dev,a.st_ino)!=(b.st_dev,b.st_ino),p
    checked+=1
    try:
        if sha(p)!=sha(q): changed.append(str(p.relative_to(slot)))
    except FileNotFoundError:
        changed.append(str(p.relative_to(slot)))
rows.append(f'neon1\tindependent_sample\t{checked} distinct source/destination inodes, {len(changed)} current-lead content differences')
# Validate the trace-to-artifact pairing, including generated C outputs omitted during the initial Claude cache copy.
lib=slot/'.lake/build/lib/lean'; ir=slot/'.lake/build/ir'
traces=0; outputs=0; stale=[]
for trace in lib.rglob('*.trace'):
    try:
        d=json.loads(trace.read_text()).get('outputs',{})
    except (ValueError, OSError):
        stale.append(f'{trace.relative_to(slot)}: invalid trace'); continue
    if not d: continue
    traces+=1
    es=d.get('o',[])+[d.get(k) for k in ('i','r','rs','c') if isinstance(d.get(k),str)]
    for artifact in es:
        h, ext=artifact.split('.',1)
        base=ir if ext=='c' else lib
        name=base/trace.relative_to(lib).with_suffix('.'+ext)
        outputs+=1
        hashfile=Path(str(name)+'.hash')
        if not name.is_file() or not hashfile.is_file() or hashfile.read_text().strip()!=h:
            stale.append(f'{trace.relative_to(slot)} -> {name.relative_to(slot)}')
rows.append(f'neon1\ttrace_output_pairs\t{traces} module traces, {outputs} advertised outputs, {len(stale)} missing or mismatched outputs')
(board/'snapshot-differences.txt').write_text('\n'.join(changed)+'\n')
(board/'trace-stale.txt').write_text('\n'.join(stale)+'\n')
(board/'verification.tsv').write_text('slot\tpath\tevidence\n'+'\n'.join(rows)+'\n')
print('\n'.join(rows))
