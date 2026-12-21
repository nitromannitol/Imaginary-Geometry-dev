"""Remove regenerated Lean compiler input JSONs at a safe idle point.
Keep all recorded Lake outputs, hashes, traces, sources and dependencies.
Run only after the current worktree build/leanir process has finished.
"""
from pathlib import Path
from datetime import datetime
import os
import sys

run = Path(__file__).resolve().parents[3]
worktree = Path(sys.argv[1]).resolve()
allowed = {run/n/'lean' for n in ('lead','claude1','claude2','neon1','neon2','neon3','neon4','neon5')}
assert worktree in allowed, worktree
ir = worktree/'.lake/build/ir'
assert ir.resolve() == ir and ir.is_dir(), ir
assert (worktree/'.lake/build/lib/lean').is_dir()
files = sorted(p for p in ir.rglob('*.setup.json') if p.is_file() and not p.is_symlink())
allocated = sum(p.stat().st_blocks*512 for p in files)
retained = {p.relative_to(ir): (p.stat().st_size,p.stat().st_mtime_ns,p.stat().st_ino)
            for p in ir.rglob('*') if p.is_file() and not p.name.endswith('.setup.json')}
print(datetime.now().astimezone().isoformat(), worktree)
print(f'{len(files)} regenerated setup JSONs, {allocated} allocated bytes ({allocated/2**30:.2f} GiB)')
print(f'{len(retained)} other IR artifacts retained')
if sys.argv[2:] != ['--remove']:
    print('Inventory only')
    sys.exit(0)
for p in files:
    p.unlink()
assert retained == {p.relative_to(ir):(p.stat().st_size,p.stat().st_mtime_ns,p.stat().st_ino)
                    for p in ir.rglob('*') if p.is_file() and not p.name.endswith('.setup.json')}
assert not list(ir.rglob('*.setup.json'))
print('Removed only setup JSONs; every other IR artifact size, mtime and inode identical.')
