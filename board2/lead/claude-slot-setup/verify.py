from pathlib import Path
import os,hashlib,subprocess
from collections import Counter
root=Path('../..').resolve(); lead=root/'lead'/'lean'; board=root/'board2/lead/claude-slot-setup'; slots=[root/f'claude{i}'/'lean' for i in (1,2)]
files=[f for f in ['lean-toolchain','lake-manifest.json','lakefile.toml','lakefile.lean'] if (lead/f).exists()]
rows=[]
def within(p,t): return os.path.commonpath([str(p.resolve()),str(t)])==str(t)
for t in slots:
 assert subprocess.check_output(['git','-C',str(t),'status','--porcelain'],text=True)==''
 assert subprocess.check_output(['git','-C',str(t),'rev-parse','HEAD'],text=True)==subprocess.check_output(['git','rev-parse','HEAD'],text=True)
 for f in files:
  assert (t/f).read_bytes()==(lead/f).read_bytes(),f
  rows.append(f'{t.parent.name}\t{f}\t{hashlib.sha256((t/f).read_bytes()).hexdigest()}')
 assert (t/'ig').resolve()==(lead/'ig').resolve()
 for p in ('.lake/packages','.lake/build/lib'):
  assert (t/p).is_dir() and not (t/p).is_symlink()
  assert within(t/p,t)
 for f in ('.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/Algebra/Basic.olean','.lake/build/lib/lean/IGBlueprint/Lib/N4_1Stage.olean','.lake/build/lib/lean/IGBlueprint/Lib/N4_1AmbientActualLossEquiv.ilean'):
  p=t/f; a=p.stat(); b=(lead/f).stat()
  assert a.st_ino!=b.st_ino and a.st_nlink==1
  assert p.read_bytes()==(lead/f).read_bytes(),f
  rows.append(f'{t.parent.name}\t{f}\tinode={a.st_ino},links={a.st_nlink},sha256={hashlib.sha256(p.read_bytes()).hexdigest()}')
# Each cache has its own files. Any hard-link count must be explained entirely
# within that cache; symlinks must resolve inside the worker's own tree.
manifest=[]
for t in slots:
 m={}; counts=Counter(); links={}
 for part in ('.lake/packages','.lake/build/lib'):
  for folder,dirs,fs in os.walk(t/part,followlinks=False):
   for name in dirs+fs:
    p=Path(folder)/name; r=str(p.relative_to(t)); st=p.lstat()
    if p.is_symlink():
     assert within(p,t),r
     m[r]=('link',os.readlink(p))
    elif p.is_file():
     k=(st.st_dev,st.st_ino); m[r]=('file',st.st_size); counts[k]+=1; links[k]=st.st_nlink
    elif p.is_dir(): m[r]=('dir',0)
 assert counts==links, 'cache has external hard links'
 manifest.append((m,set(counts)))
 assert len(counts)>1000
 rows.append(f'{t.parent.name}\tcache_manifest\t{len(m)} entries, {len(counts)} private regular-file inodes')
assert manifest[0][0]==manifest[1][0], 'cache manifest mismatch'
assert not manifest[0][1]&manifest[1][1], 'shared inodes'
(board/'verification.tsv').write_text('slot\tpath\tevidence\n'+'\n'.join(rows)+'\n')
print('\n'.join(rows))
