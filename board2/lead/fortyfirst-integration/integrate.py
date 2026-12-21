from pathlib import Path
import subprocess as s,sys
d=Path(sys.argv[1])
groups=[('w1', '/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/sol1/lean', '9e1c4bfb36b4d72d91df426956358b70622521eb', ['4735ae2ee77fe47d380554aa7310646d194a8fcb']), ('w3', '/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/sol3/lean', '805677b0233b76ef94a957da3d0fa89b49635bb3', ['805677b0233b76ef94a957da3d0fa89b49635bb3'])]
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
        assert all((status=='A' or (w=='w3' and status=='M' and path=='IGBlueprint/Lib/N29_4ForceWindow.lean')) and path.startswith('IGBlueprint/Lib/') and path.endswith('.lean') for status,path in changes),changes
        for status,path in changes:
            if status=='A': assert not Path(path).exists(),path
            else: assert git('rev-parse',f'HEAD:{path}')==git('rev-parse',f'{c}^:{path}'),path
            sha=git('rev-parse',f'{c}:{path}')
            rows.append((w,c,path,sha))
        patch=s.check_output(['git','show','--binary','--format=fuller',c])
        (d/'patches'/f'{w}-{c}.patch').write_bytes(patch)
        check=s.run(['git','show','--check','--format=oneline',c],text=True,capture_output=True)
        (d/'patches'/f'{w}-{c}.diff-check.log').write_text(check.stdout+check.stderr)
        assert check.returncode==0,check.stdout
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
