from pathlib import Path
import subprocess as s,sys
d=Path(sys.argv[1])
groups=[
('w2',Path('../../sol2/lean').resolve(),'1049326621b4fe091e259fa49596af127bb8ff0c',['53a1e9d6b51b272f5b1bd3f29d6a11e541ca13e6']),
('w3',Path('../../sol3/lean').resolve(),'b717f4c44eaeee8f1ab1a3c641155024bd9ad403',['9935f5f20f43a915eadead3fdb744fe4fd2304c8','9e1011daa377b0fdd95c82b5394b99891b913e04','b717f4c44eaeee8f1ab1a3c641155024bd9ad403'])]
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
        assert all(status in ('A','M') and path.startswith('IGBlueprint/Lib/') and path.endswith('.lean') for status,path in changes),changes
        for status,path in changes:
            if status=='A':
                assert not Path(path).exists(),path
            else:
                assert path=='IGBlueprint/Lib/N4_1AmbientEvolutionCoeff.lean',path
                assert git('rev-parse',f'HEAD:{path}')==git('rev-parse',f'{c}^:{path}')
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
