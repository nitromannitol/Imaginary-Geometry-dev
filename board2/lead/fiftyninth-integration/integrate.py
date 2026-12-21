from pathlib import Path
import subprocess as s, sys, csv, re
from collections import defaultdict
d=Path(sys.argv[1]).resolve(); root=Path('../..').resolve()
groups=defaultdict(list)
for r in csv.DictReader((d/'review-candidate-commits.tsv').open(), delimiter='\t'):
    assert r['diff_check']=='0'
    groups[r['worker']].append(r['commit'])
paths={'w1':'sol1','w2':'sol2','w3':'sol3'}
def git(*args): return s.check_output(['git',*args],text=True).strip()
assert not git('status','--short')
rows=[]; cs=[]; virtual={}
for w in sorted(groups):
    for c in groups[w]:
        s.run(['git','fetch',str(root/paths[w]/'lean'),c],check=True)
        changes=[line.split('\t') for line in git('diff-tree','--no-commit-id','-r','--name-status',c).splitlines()]
        assert all(status in ('A','M') and path.startswith('IGBlueprint/Lib/') and path.endswith('.lean') for status,path in changes)
        for status,path in changes:
            if status=='A': assert path not in virtual and not Path(path).exists(),path
            else:
                before=virtual[path] if path in virtual else git('rev-parse',f'HEAD:{path}')
                assert before==git('rev-parse',f'{c}^:{path}'),path
            sha=git('rev-parse',f'{c}:{path}'); virtual[path]=sha; rows.append((w,c,path,sha))
        patch=s.check_output(['git','show','--binary','--format=fuller',c])
        archived=(d/'patches'/f'{w}-{c}.patch').read_bytes()
        # Git abbreviates blob IDs according to the local object database.
        # Compare the exact patch body and full index object identities.
        normalize=lambda p: re.sub(rb'^index [^\n]*$',b'index',p,flags=re.M)
        assert normalize(patch)==normalize(archived)
        full_args=['show','--binary','--full-index','--no-decorate','--format=fuller',c]
        assert s.check_output(['git',*full_args])==s.check_output(['git','-C',str(root/paths[w]/'lean'),*full_args])
        s.run(['git','show','--check','--format=oneline',c],check=True,stdout=s.DEVNULL)
        cs.append((w,c,len(changes)))
(d/'candidate-blobs.tsv').write_text('worker\tcommit\tpath\tblob\n'+''.join('\t'.join(r)+'\n' for r in rows))
with (d/'integrated.tsv').open('w') as out:
    out.write('worker\tworker_commit\tlead_commit\tpaths\n')
    for w,c,n in cs:
        res=s.run(['git','cherry-pick',c],text=True,capture_output=True)
        with (d/'cherry-picks.log').open('a') as l:l.write(res.stdout+res.stderr)
        assert res.returncode==0,res.stdout+res.stderr
        for rw,rc,path,sha in rows:
            if rc==c: assert git('rev-parse',f'HEAD:{path}')==sha
        out.write(f'{w}\t{c}\t{git("rev-parse","HEAD")}\t{n}\n')
(d/'worker-targets.txt').write_text('\n'.join(sorted({path[:-5].replace('/','.') for _,_,path,_ in rows}))+'\n')
print('Integrated',len(cs),'worker commits;',len(rows),'exact path entries')
