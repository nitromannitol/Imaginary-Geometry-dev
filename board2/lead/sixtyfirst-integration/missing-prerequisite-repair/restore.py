"""Restore the two reviewed missing precursor commits after the failed check exits."""
from pathlib import Path
import csv
import hashlib
import subprocess as sp

board=Path(__file__).resolve().parent
repo=Path('../../sol2/lean').resolve()
expected='d968414dcb41af475279d540f78c5d4c3dd1789a'
assert sp.check_output(['git','rev-parse','HEAD'],text=True).strip()==expected
assert not sp.check_output(['git','status','--porcelain'],text=True).strip()
rows=list(csv.DictReader((board/'exact-restore.tsv').open(),delimiter='\t'))
assert len(rows)==6
for r in rows:
    assert not Path(r['path']).exists()
    raw=sp.check_output(['git','-C',str(repo),'show',f"{r['commit']}:{r['path']}"])
    assert hashlib.sha256(raw).hexdigest()==r['sha256']
for sha in (board/'commits.txt').read_text().splitlines():
    sp.run(['git','fetch',str(repo),sha],check=True)
    assert sp.check_output(['git','show','--binary','--full-index','--no-decorate','--format=fuller',sha])==sp.check_output(['git','-C',str(repo),'show','--binary','--full-index','--no-decorate','--format=fuller',sha])
    sp.run(['git','cherry-pick',sha],check=True)
    for r in rows:
        if r['commit']==sha:
            assert sp.check_output(['git','rev-parse',f"HEAD:{r['path']}"],text=True).strip()==r['blob']
            assert hashlib.sha256(Path(r['path']).read_bytes()).hexdigest()==r['sha256']
assert not sp.check_output(['git','status','--porcelain'],text=True).strip()
print(sp.check_output(['git','rev-parse','HEAD'],text=True).strip())
