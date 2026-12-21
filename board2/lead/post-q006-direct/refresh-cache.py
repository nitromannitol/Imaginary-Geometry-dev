"""Verify an independent board-only copy of the current actual library."""
from pathlib import Path
import hashlib, random, subprocess, sys

board = Path(__file__).resolve().parent
expected = sys.argv[1]
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==expected
assert not subprocess.check_output(['git','status','--porcelain'],text=True).strip()
source = Path('.lake/build/lib/lean').resolve()
target = board/'olean'
old = board.parent/'next-direct-modules/olean'
assert source.is_dir() and old.is_dir() and not target.exists()
assert board.parent in old.resolve().parents and source!=old.resolve()
old.rename(target)
subprocess.run(['rsync','-a','--delete',str(source)+'/',str(target)+'/'],check=True)
paths = {p.relative_to(source) for p in source.rglob('*') if p.is_file()}
other = {p.relative_to(target) for p in target.rglob('*') if p.is_file()}
assert paths==other
for rel in sorted(paths):
    a=(source/rel).stat();b=(target/rel).stat()
    assert a.st_size==b.st_size and b.st_nlink==1
    assert (a.st_dev,a.st_ino)!=(b.st_dev,b.st_ino)
count=min(len(paths),2000)
for rel in random.Random(4201).sample(sorted(paths),count):
    assert hashlib.sha256((source/rel).read_bytes()).digest()==hashlib.sha256((target/rel).read_bytes()).digest(),rel
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==expected
(board/'cache-HEAD').write_text(expected+'\n')
print(f'{len(paths)} files on both sides, all sizes match, no shared inodes, no hardlinks, {count} sampled SHA256 matches.')
