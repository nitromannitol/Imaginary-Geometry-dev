from pathlib import Path
import re,hashlib
b=Path(__file__).resolve().parent
rows={}
expressions={}
for side in ('old','new'):
    text=(b/f'{side}-declarations.log').read_text()
    assert not re.search(r'error:|unknown constant',text)
    # Each record is followed by the repr of the expression and VALUE / value repr.
    blocks=re.split(r'(?m)^C ',text)[1:]
    rr={};ex={}
    for block in blocks:
        row,expression=block.split('\n',1)
        name=row.split()[0]
        expression=expression.split('\nOWNER ',1)[0].strip()
        ty,val=expression.split('\nVALUE\n',1)
        rr[name]='C '+row
        ex[name]=(ty,val)
    assert len(rr)==len(blocks)==5,rr
    rows[side]=rr
    expressions[side]=ex
    (b/f'{side}-rows.txt').write_text('\n'.join(sorted(rr.values()))+'\n')
assert rows['old'].keys()==rows['new'].keys()
assert expressions['old'].keys()==expressions['new'].keys()
delta=[]
baseline=(b/'audit-base-before.txt').read_text().splitlines()
assert len(baseline)==len(set(baseline))
updated=list(baseline)
for name,old in rows['old'].items():
    new=rows['new'][name]
    assert old in baseline
    assert expressions['old'][name][0]==expressions['new'][name][0],name
    if name=='IGBlueprint.Aimed':
        assert old.split()[:-1]==new.split()[:-1] and old!=new
        assert expressions['old'][name][1]!=expressions['new'][name][1]
        updated[updated.index(old)]=new
        delta.append((old,new))
    else:
        assert old==new and expressions['old'][name]==expressions['new'][name],name
assert len(delta)==1
(b/'audit-base-candidate.txt').write_text('\n'.join(updated)+'\n')
(b/'audit-row-delta.tsv').write_text('\n'.join('\t'.join(x) for x in delta)+'\n')
print('Exactly five original declarations; all elaborated names and types byte-identical, four exact full-value records unchanged.')
print('Sole authorized body record',delta[0])
for name in ('audit-base-before.txt','audit-base-candidate.txt','audit-row-delta.tsv','old-declarations.log','new-declarations.log'):
    print(name,hashlib.sha256((b/name).read_bytes()).hexdigest())
