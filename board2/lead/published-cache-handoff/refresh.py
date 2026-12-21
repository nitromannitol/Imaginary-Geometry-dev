"""Copy verified published artifacts to an idle independent C/Neon slot.
Only the worker may invoke this on its own tree after merging published main."""
from pathlib import Path
import os
import shutil
import subprocess as sp
import sys
from datetime import datetime, timezone

folder=Path(__file__).resolve().parent
run=folder.parents[2]
tree=Path.cwd().resolve()
allowed={run/n/'lean' for n in ('claude1','claude2','neon1','neon2','neon3','neon4','neon5')}
assert tree in allowed,tree
head=sys.argv[1]
cache=folder/head
assert (cache/'READY').read_text().strip()==head
assert (cache/'HEAD').read_text().strip()==head
sp.run(['git','merge-base','--is-ancestor',head,'HEAD'],check=True)
src=cache/'build'
dst=tree/'.lake/build'
assert dst.resolve()==dst and dst.is_dir()
assert (dst/'lib').resolve()==dst/'lib' and (dst/'ir').resolve()==dst/'ir'
# The entire operation is run by the worker at its own safe idle point.
# Refuse a live Lean/Lake process or immutable LQ ticket in this worktree.
for p in Path('/proc').iterdir():
    if not p.name.isdecimal():
        continue
    try:
        if (p/'cwd').resolve()==tree and (p/'comm').read_text().strip() in ('lean','lake','leanir'):
            raise RuntimeError(f'Active build process {p.name}')
    except (OSError,FileNotFoundError):
        pass
queue=Path('/mnt/bigfiles/lean-coord-suna/teams/.lq/queue')
for p in queue.iterdir():
    try:
        assert not p.read_text().startswith(str(tree)+' '),f'Queued ticket {p.name}'
    except FileNotFoundError:
        pass
assert shutil.disk_usage(run).free>70*2**30,'Disk reserve'
# Retain output groups for modules whose worker source differs from the
# published source. New worker proof modules absent from the stable
# snapshot are naturally retained. Lake validates all copied traces.
changed=set(sp.check_output(['git','diff','--name-only',head,'--'],text=True).splitlines())
changed.update(sp.check_output(['git','ls-files','--others','--exclude-standard'],text=True).splitlines())
stems={p[:-5] for p in changed if p.endswith('.lean')}
def selected(p):
    rel=p.relative_to(src)
    if rel.parts[:2]==('lib','lean'):
        n=Path(*rel.parts[2:])
    elif rel.parts[:1]==('ir',):
        n=Path(*rel.parts[1:])
    else:
        return True
    return str(n.with_name(n.name.split(".",1)[0])) not in stems
files=[]
for p in (src/'lib').rglob('*'):
    if p.is_file() and selected(p):
        files.append(str(p.relative_to(src)))
for p in (src/'ir').rglob('*'):
    if p.is_file() and (p.name.endswith('.c') or p.name.endswith('.c.hash')) and selected(p):
        files.append(str(p.relative_to(src)))
owner={'claude1':'c1','claude2':'c2','neon1':'n1','neon2':'n2','neon3':'n3','neon4':'n4','neon5':'n5'}[tree.parent.name]
log=run/'board2'/owner/('cache-refresh-'+head[:8]+'-'+datetime.now(timezone.utc).strftime('%H%M%SZ'))
log.mkdir()
manifest=log/'files.txt'
manifest.write_text('\n'.join(sorted(files))+'\n')
with (log/'rsync.log').open('w') as out:
    sp.run(['nice','-n','10','ionice','-c3','rsync','-rt','--stats','--files-from='+str(manifest),str(src)+'/',str(dst)+'/'],stdout=out,stderr=sp.STDOUT,check=True)
with (log/'verify.log').open('w') as out:
    sp.run([sys.executable,str(folder/'verify.py'),str(src),str(dst),str(manifest)],stdout=out,stderr=sp.STDOUT,check=True)
print((log/'verify.log').read_text())
print(log)
