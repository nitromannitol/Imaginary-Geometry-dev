"""Private old-context cache for the exact proposed declaration move."""
import hashlib,re,shutil,subprocess
from pathlib import Path
board=Path(__file__).resolve().parent
stable=board.parent/'next-direct-modules/olean'
target=board/'olean'
assert (stable.parent/'cache-HEAD').read_text().strip()=='2927f23f857860ac9031ad86caaf6a4f72f0fbd4'
assert not target.exists()
pending=['IGBlueprint.S42Continuation']
seen=set()
while pending:
    m=pending.pop()
    if m in seen:continue
    seen.add(m)
    p=Path(m.replace('.','/')+'.lean')
    # Use the exact previously verified published source graph.
    text=subprocess.check_output(['git','show',f'2927f23f:{p}'],text=True)
    pending.extend(re.findall(r'^import (IGBlueprint(?:\.\S+)?)',text,re.M))
count=0
for m in sorted(seen):
    p=Path(m.replace('.','/'))
    d=target/p.parent
    d.mkdir(parents=True,exist_ok=True)
    ole=stable/p.with_suffix('.olean')
    assert ole.exists(),ole
    for f in ole.parent.glob(p.name+'.*'):
        if f.name.startswith(p.name+'.olean') or f.name.startswith(p.name+'.ilean'):
            to=d/f.name
            shutil.copy2(f,to)
            assert f.stat().st_size==to.stat().st_size and f.stat().st_ino!=to.stat().st_ino and to.stat().st_nlink==1
            count+=1
root=board/'sources/IGBlueprint'
root.mkdir(parents=True,exist_ok=True)
shutil.copy2(board/'OutwardAssertions.new.lean',root/'OutwardAssertions.lean')
shutil.copy2(board/'S42Continuation.new.lean',root/'S42Continuation.lean')
print('Exact pre-move local import closure',len(seen),'modules.',count,'independent artifacts.')
