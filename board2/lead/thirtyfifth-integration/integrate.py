from pathlib import Path
import subprocess as s,sys
d=Path(sys.argv[1])
groups=[
('w2',Path('../../sol2/lean').resolve(),'f3439b3c171aac0077bc9410e499067f1bc676b2',['99425530afd62c6f4783848bfc28dd0a78ff92d9']),
('w3',Path('../../sol3/lean').resolve(),'b00a6f498cc6119622daa7e10dbaabf5fdb69cb3',['bf6ffba49de2f15be0350d8fe851541e5c850b83','76057f28a45f0ef9c8fc28cf1aaf45cc521dd048','94919878e04404aeeb178b1474ed4ff34171be29','b00a6f498cc6119622daa7e10dbaabf5fdb69cb3'])]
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
            assert ((c.startswith('76057f2') and 'N29_4PlaneGreen.lean:97: trailing whitespace.' in check.stdout) or
                (c.startswith('9491987') and 'N29_4PlaneFamily.lean:83: trailing whitespace.' in check.stdout)),check.stdout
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
