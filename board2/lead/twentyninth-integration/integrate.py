from pathlib import Path
import subprocess as s,sys
d=Path(sys.argv[1])
groups=[
('w1',Path('../../sol1/lean').resolve(),'9741cb78f0091617c0b5e7de58a93d112a564f84',['9741cb78f0091617c0b5e7de58a93d112a564f84']),
('w3',Path('../../sol3/lean').resolve(),'a01f87a6e4a43af207de4636b61c3bb7eaaf9060',['1f7967e4e72c565c102c0e268eac282f2a41f1b5','98c8e8aceac74089b09c4c7487427634829297e4','ca65a75bff0482baab12c7906436750c6d3ed37a','d9d4c0bc98d4c714cd94b96482ee77618380a2e3'])]
def git(*args):
    return s.check_output(['git',*args],text=True).strip()
assert not git('status','--short')
rows=[]
cs=[]
for w,p,tip,commits in groups:
    s.run(['git','fetch',str(p),tip],check=True)
    for c in commits:
        s.run(['git','merge-base','--is-ancestor',c,tip],check=True)
        changes=[line.split('\t') for line in git('diff-tree','--no-commit-id','-r','--name-status',c).splitlines()]
        assert all(status=='A' and path.startswith('IGBlueprint/Lib/') and path.endswith('.lean') for status,path in changes),changes
        for status,path in changes:
            assert not Path(path).exists(),path
            sha=git('rev-parse',f'{c}:{path}')
            rows.append((w,c,path,sha))
        patch=s.check_output(['git','show','--binary','--format=fuller',c])
        (d/'patches'/f'{w}-{c}.patch').write_bytes(patch)
        check=s.run(['git','show','--check','--format=oneline',c],text=True,capture_output=True)
        (d/'patches'/f'{w}-{c}.diff-check.log').write_text(check.stdout+check.stderr)
        if check.returncode:
            assert c.startswith('9741cb7') and 'N21_2NearZeroNorm.lean:24: trailing whitespace.' in check.stdout,check.stdout
        cs.append((w,c,len(changes)))
(d/'candidate-blobs.tsv').write_text('worker\tcommit\tpath\tblob\n'+''.join('\t'.join(r)+'\n' for r in rows))
(d/'candidate-commits.tsv').write_text('worker\tcommit\tpaths\n'+''.join(f'{w}\t{c}\t{n}\n' for w,c,n in cs))
with (d/'integrated.tsv').open('w') as out:
    out.write('worker\tworker_commit\tlead_commit\tpaths\n')
    for w,c,n in cs:
        res=s.run(['git','cherry-pick',c],text=True,capture_output=True)
        with (d/'cherry-picks.log').open('a') as l:l.write(res.stdout+res.stderr)
        assert res.returncode==0,res.stdout+res.stderr
        for rw,rc,path,sha in rows:
            if rc==c: assert git('rev-parse',f'HEAD:{path}')==sha
        out.write(f'{w}\t{c}\t{git("rev-parse","HEAD")}\t{n}\n')
(d/'targets.txt').write_text(''.join(path[:-5].replace('/','.')+'\n' for w,c,path,sha in rows))
print('Integrated',len(cs),'commits;',len(rows),'exact new files')
