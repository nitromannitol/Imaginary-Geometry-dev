from pathlib import Path
import subprocess as s,sys
d=Path(sys.argv[1])
groups=[('w1', '/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/sol1/lean', 'b6ec72e514a4165ce9db77ac8b2d819d96d63fa5', ['158ee625e40e33989b74010ea7be133dc820b7d4', 'e1aab1e0e15724ddd1c0856a3837c425add93e74', 'e5ebc2bd4994a2afc2d293bf78fbb515521bc5a9', 'e70f54ed7f49fc21b2113fa27ff7f2902104b12e', 'a06dc9754aa90c87d5aaa2691aec2b929cb85cb4', 'eb31099212c165d83beb7d2fcd8a7b4717777cf7', 'b6ec72e514a4165ce9db77ac8b2d819d96d63fa5']), ('w2', '/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/sol2/lean', '6f8951d337d5bd7dcff5a48985e99be28b7d57b4', ['8f2988bc3f82391c2ca86d86ce5458bc2c105602', '493805e96bbac46715c34272fcfe468f139329d0', 'bb9e51f911e32488d95668e5bfcecff77c98772b', '3746c4c98b4dbe3ef88c2b0b03de15fc23fb714a', '10ebb2b47c4a3b4a996a35c0dd00ab83137ab4c5', '6f8951d337d5bd7dcff5a48985e99be28b7d57b4']), ('w3', '/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/sol3/lean', 'f9befb5c0d2b732e20782f62347afb91d1d1cf80', ['a412f7f9354bdec9daf97296e8adf800f665543a', '202356a975af463d09f6cf7a217d1e84f21a96d4', '727a40ef9a8782eb7d44c117fdcaca45b0601cd5', '886f59521b53119db86c27c0331ee1d630ce57d5', '690045645575b991fef6ecfbbc19e3b3116a12d8', '73c9114f19cd0d330f64f3efeb85480d9f3998d4', 'f9befb5c0d2b732e20782f62347afb91d1d1cf80'])]
def git(*args):
    return s.check_output(['git',*args],text=True).strip()
assert not git('status','--short')
rows=[]
cs=[]
virtual={}
for w,p,tip,commits in groups:
    s.run(['git','fetch',str(p),tip],check=True)
    for c in commits:
        s.run(['git','merge-base','--is-ancestor',c,tip],check=True)
        changes=[line.split('\t') for line in git('diff-tree','--no-commit-id','-r','--name-status',c).splitlines()]
        approved_roots={
            'b6ec72e514a4165ce9db77ac8b2d819d96d63fa5':'IGBlueprint/S21Entrance.lean',
            'f9befb5c0d2b732e20782f62347afb91d1d1cf80':'IGBlueprint/S35Fusion.lean'}
        assert all(status in ('A','M') and path.endswith('.lean') and
            (path.startswith('IGBlueprint/Lib/') or (status=='M' and approved_roots.get(c)==path)) for status,path in changes),changes
        for status,path in changes:
            if status=='A': assert path not in virtual and not Path(path).exists(),path
            else:
                before=virtual[path] if path in virtual else git('rev-parse',f'HEAD:{path}')
                assert before==git('rev-parse',f'{c}^:{path}'),path
            sha=git('rev-parse',f'{c}:{path}')
            virtual[path]=sha
            rows.append((w,c,path,sha))
        patch=s.check_output(['git','show','--binary','--format=fuller',c])
        (d/'patches'/f'{w}-{c}.patch').write_bytes(patch)
        check=s.run(['git','show','--check','--format=oneline',c],text=True,capture_output=True)
        (d/'patches'/f'{w}-{c}.diff-check.log').write_text(check.stdout+check.stderr)
        if check.returncode!=0:
            assert c=='727a40ef9a8782eb7d44c117fdcaca45b0601cd5' and 'IGBlueprint/Lib/N35_2CutShape.lean:50: trailing whitespace.' in check.stdout,check.stdout
            assert check.stdout.count('trailing whitespace.')==1,check.stdout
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
