from pathlib import Path
import hashlib
b=Path(__file__).resolve().parent
base=set(Path('/mnt/bigfiles/lean-coord-suna/codex-takeover/verification-20261217/ig/audit-base.txt').read_text().splitlines())
dumps={};rows={}
for side in ['old','new']:
    lines=(b/f'{side}-declarations.log').read_text().splitlines()
    groups={}
    for line in lines:
        if line.startswith('OWNER '):
            _,module,row=line.split(' ',2)
            groups.setdefault(module,[]).append(row)
    dumps[side]='\n'.join(line for line in lines if not line.startswith('OWNER '))+'\n'
    rows[side]=[line for line in lines if line.startswith('C ')]
    assert rows[side] and len(rows[side])==len(set(rows[side]))
    assert sorted(row for group in groups.values() for row in group)==sorted(rows[side])
    assert all(row in base for row in rows[side]), [row for row in rows[side] if row not in base]
    assert all(' AXIOM ' not in row for row in rows[side])
    (b/f'{side}-rows.txt').write_text('\n'.join(rows[side])+'\n')
    (b/f'{side}-expressions.txt').write_text(dumps[side])
    for module,rs in sorted(groups.items()):
        print(side,module,len(rs),hashlib.sha256(('\n'.join(sorted(rs))+'\n').encode()).hexdigest())
assert rows['old']==rows['new'] and dumps['old']==dumps['new']
print('Exact identical elaborated name, type and value expressions for',len(rows['old']),'frozen rows; all rows match active audit baseline.')
print('expression SHA256',hashlib.sha256(dumps['new'].encode()).hexdigest())
