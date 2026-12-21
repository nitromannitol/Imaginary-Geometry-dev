"""Extend the actual verification lists for the exact six recovered modules."""
from pathlib import Path
import csv
import re

board=Path(__file__).resolve().parent.parent
repair=Path(__file__).resolve().parent
rows=list(csv.DictReader((repair/'exact-restore.tsv').open(),delimiter='\t'))
new=list(csv.DictReader((repair/'declarations.tsv').open(),delimiter='\t'))
assert len(rows)==6 and len(new)==14
p=board/'all-actual-targets.txt'
old=p.read_text().splitlines()
mods={r['path'][:-5].replace('/','.') for r in rows}
assert len(old)==206 and not mods.intersection(old)
p.write_text('\n'.join(sorted(set(old)|mods))+'\n')
p=board/'Axioms-w2.tsv'
old=list(csv.DictReader(p.open(),delimiter='\t'))
assert not set(r['declaration'] for r in old).intersection(r['declaration'] for r in new)
with p.open('a') as f:
    w=csv.DictWriter(f,fieldnames=['module','declaration'],delimiter='\t',lineterminator='\n')
    w.writerows(new)
p=board/'Axioms-w2.lean'
s=p.read_text()
imports=''.join(f'import {m}\n' for m in sorted(mods))
assert not any(f'import {m}\n' in s for m in mods)
# All imports must precede every probe command.
p.write_text(imports+s+''.join(f"#print axioms {r['declaration']}\n" for r in new))
p=board/'verify-targets-and-probes.sh';s=p.read_text();assert '-eq 206' in s
p.write_text(s.replace('-eq 206','-eq 212'))
count=sum(len(re.findall(r'^#print axioms (\S+)$',(board/f'Axioms-{w}.lean').read_text(),re.M)) for w in ('w1','w2','w3','c1','c2','n1','lead'))
assert count==642,count
print('212 actual targets; 642 exact imported probe records.')
