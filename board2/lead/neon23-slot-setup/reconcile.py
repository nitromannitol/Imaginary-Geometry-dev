"""Validate and repair only the new slot's copied trace/output pairs.

The lead is actively rebuilding, so a module may be replaced during rsync.
Copy a coherent freshly emitted group when possible. If the source has an
incomplete group, remove that new slot's orphan trace only; Lake can then
revalidate that module normally. Never modify source caches.
"""
from pathlib import Path
import sys,json,shutil,hashlib
root=Path(sys.argv[1]).resolve();slot=root/sys.argv[2]/'lean';src=root/'lead/lean';board=root/'board2/lead/neon23-slot-setup'
lib=Path('.lake/build/lib/lean');ir=Path('.lake/build/ir')

def info(tree,rel):
    t=tree/lib/rel
    raw=t.read_bytes();d=json.loads(raw).get('outputs',{})
    es=d.get('o',[])+[d.get(k) for k in ('i','r','rs','c') if isinstance(d.get(k),str)]
    pairs=[]
    for a in es:
        h,ext=a.split('.',1)
        p=(ir if ext=='c' else lib)/rel.with_suffix('.'+ext)
        pairs.append((p,Path(str(p)+'.hash'),h))
    return raw,pairs

def good(tree,pairs):
    try:return all((tree/p).is_file() and (tree/h).read_text().strip()==v for p,h,v in pairs)
    except (OSError,ValueError):return False

bad=[];repaired=[];omitted=[]
for trace in (slot/lib).rglob('*.trace'):
    rel=trace.relative_to(slot/lib)
    try:
        raw,ps=info(slot,rel)
        if good(slot,ps):continue
    except (OSError,ValueError,KeyError):pass
    bad.append(rel)
    # The source group can undergo another replacement at any moment.
    # A new destination trace is installed only if all copied hashes and
    # source trace bytes still match the captured complete group.
    for attempt in range(3):
        try:
            raw,ps=info(src,rel)
            if not ps or not good(src,ps):continue
            for f,h,_ in ps:
                for p in (f,h):
                    (slot/p).parent.mkdir(parents=True,exist_ok=True)
                    shutil.copy2(src/p,slot/p)
            if (src/lib/rel).read_bytes()!=raw or not good(slot,ps):continue
            trace.write_bytes(raw)
            repaired.append(str(rel));break
        except (OSError,ValueError,KeyError):continue
    else:
        trace.unlink(missing_ok=True)
        omitted.append(str(rel))
(board/(sys.argv[2]+'-trace-repairs.txt')).write_text('\n'.join(repaired)+'\n')
(board/(sys.argv[2]+'-orphan-traces.txt')).write_text('\n'.join(omitted)+'\n')
print(f'{sys.argv[2]} checked snapshot trace groups: {len(bad)} initially incomplete, {len(repaired)} coherent repairs, {len(omitted)} orphan destination traces removed.')
