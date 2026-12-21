from pathlib import Path
import csv
import re
import subprocess as sp

board = Path(__file__).resolve().parent
root = Path.cwd().parent.parent
team = board.parent.parent
logs = Path('/mnt/bigfiles/lean-coord-suna/teams/.lq/logs')
worker_dirs={'w1':'sol1','w2':'sol2','w3':'sol3','c2':'claude2'}
chosen={
 'w1':['61e86b1','0b82b4b','150accf','23f4c14','a71bcb5','b39a9d6','baca846','52a38c8','8605819','25c62fa','8c6fa19','f5fe57f','625070c','9d4eaca'],
 'w2':['0041af8','c86ad84','36eec06','d247643','3e86668','5f418f2','4b39e0c','e7e16c7','6263178','0a1f538','05f126a'],
 'w3':['f776df9','5abd295','b38530d','4735f14','7c5d60d'],
 'c2':['1201173a','41943ff4','0305d662','2c41fcbf','ea505ffd'],
}

def git(repo,*args):
    return sp.check_output(['git','-C',str(repo),*args],text=True).strip()

standard={'propext','Classical.choice','Quot.sound'}
record=re.compile(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",re.M)

def records(log):
    rr=record.findall(log)
    assert rr
    for d,ax in rr:
        assert {a.strip() for a in ax.split(',') if a.strip()}<=standard,(d,ax)
    return [d for d,_ in rr]

remote=dict((ref.rsplit('/',1)[1],sha) for sha,ref in (line.split() for line in git(Path.cwd(),'ls-remote','github',*[f'refs/heads/team/{w}' for w in chosen]).splitlines()))
cs=[];bs=[];ds=[];patches=[];ev=[];white=[]
for w,shorts in chosen.items():
    repo=root/worker_dirs[w]/'lean'
    for short in shorts:
        sha=git(repo,'rev-parse',short)
        sp.run(['git','-C',str(repo),'merge-base','--is-ancestor',sha,remote[w]],check=True)
        check=sp.run(['git','-C',str(repo),'diff','--check',sha+'^',sha],text=True,capture_output=True)
        if check.returncode:
            assert not check.stderr
            assert all('trailing whitespace.' in l for l in check.stdout.splitlines() if not l.startswith('+')),check.stdout
            for line in check.stdout.splitlines():
                if 'trailing whitespace.' in line:
                    path,number,_=line.split(':',2)
                    white.append((sha,path,int(number)))
        paths=git(repo,'diff-tree','--no-commit-id','--name-only','-r',sha).splitlines()
        cs.append([w,sha,len(paths),check.returncode])
        patches.append((w,sha,sp.check_output(['git','-C',str(repo),'show','--binary','--format=fuller',sha])))
        for p in paths:
            assert p.startswith('IGBlueprint/Lib/') and p.endswith('.lean') and not Path(p).exists(),p
            parent=next((r[3] for r in reversed(bs) if r[1]==p),'0'*40)
            if parent=='0'*40:
                assert git(repo,'diff-tree','--no-commit-id','--diff-filter=A','--name-only','-r',sha,'--',p)==p
            else:
                assert w=='w2' and short=='6263178' and p.endswith('N59_2JoinedExteriorData.lean')
                assert git(repo,'rev-parse',f'{sha}^:{p}')==parent
            bs.append([sha,p,parent,git(repo,'rev-parse',f'{sha}:{p}')])
            src=git(repo,'show',f'{sha}:{p}')
            assert not re.search(r'(?m)^\s*(?:axiom|sorry|admit)\b|\b(?:sorry|admit)\s*$',src),p
            stem=Path(p).stem
            if w=='w1':
                batch='1435' if short=='8605819' else ('1444' if short in ['25c62fa','8c6fa19','f5fe57f','625070c','9d4eaca'] else '1426')
                directory=team/'w1'/f'queue-rebalance-{batch}'/'results'
                probe=directory/f'Audit-{stem}.log'
                built=directory/'ActualGroup.log'
                assert 'Build completed successfully' in built.read_text(),p
                evidence=records(probe.read_text())
            elif w=='w2':
                batch=('20261220-192803' if short in ['0041af8','c86ad84'] else
                       '20261220-193323' if short in ['36eec06','d247643'] else
                       '20261220-193720' if short in ['3e86668','5f418f2','4b39e0c'] else
                       '20261220-194347' if short=='e7e16c7' else
                       '20261220-195122' if short in ['6263178','0a1f538'] else '20261220-195634')
                directory=team/'w2/joined-verification'/batch
                probe=directory/f'{stem[5:]}.log'
                built=directory/'build.log'
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                assert f'{stem[5:]}\t0' in (directory/'results.tsv').read_text(),p
                evidence=records(probe.read_text())
            elif w=='w3':
                first=short in ['f776df9','5abd295']
                built=logs/(('1220-193834-2471184' if short=='7c5d60d' else '1220-192034-2402904' if first else '1220-192947-2441763')+'-lean.log')
                probe=logs/(('1220-195525-2519895' if short=='7c5d60d' else '1220-192711-2432918' if first else '1220-193239-2455000')+'-lean.log')
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                evidence=records(probe.read_text())
            else:
                built=probe=logs/(({'1201173a':'1220-192636-2431456','41943ff4':'1220-192915-2439547','0305d662':'1220-193228-2454216','2c41fcbf':'1220-194007-2474877','ea505ffd':'1220-194007-2474877'}[short])+'-lean.log')
                probefile=team/'c2/probes'/f'A_{stem}.lean'
                log=probe.read_text()
                assert f'Built IGBlueprint.Lib.{stem}' in log,p
                assert f'=== probe rc 0 {probefile}' in log,p
                evidence=records(log.split(f'=== probe rc 0 {probefile}')[0].rsplit(f'=== probe {probefile}',1)[1])
                assert evidence==re.findall(r'^#print axioms (\S+)$',probefile.read_text(),re.M),p
            locals_=re.findall(r'(?m)^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+([^\s:{(]+)',src)
            selected=[d for d in evidence if any(d.endswith('.'+name) for name in locals_)]
            missing=[name for name in locals_ if not any(d.endswith('.'+name) for d in selected)]
            # Actual worker theorem probes may already transitively check a
            # definition in their types. Enumerate every public definition
            # explicitly for the lead's imported check too.
            if missing:
                assert w=='w2' and selected,(p,locals_,selected)
                definitions=re.findall(r'(?m)^(?:noncomputable )?(?:def|abbrev)\s+([^\s:{(]+)',src)
                assert all(name in definitions for name in missing),(p,missing)
                selected.extend('IGBlueprint.Lib.N59_2.'+name for name in missing)
                print('Additional explicit lead definition probes',p,missing)
            assert len(selected)==len(locals_),(p,locals_,selected)
            module=p[:-5].replace('/','.')
            if parent!='0'*40:
                assert set(r[2] for r in ds if r[1]==module)==set(selected)
                ds=[r for r in ds if r[1]!=module]
            ds.extend((w,module,name) for name in selected)
            ev.append((w,sha,p,str(built),str(probe),len(selected)-len(missing)))
assert len(ds)==len({x[2] for x in ds})
for w,sha,patch in patches:
    (board/'patches'/f'{w}-{sha}.patch').write_bytes(patch)
for name,head,rows in [('review-candidate-commits.tsv',('worker','commit','paths','diff_check'),cs),('review-virtual-blobs.tsv',('commit','path','parent_blob','new_blob'),bs),('all-worker-public-declarations.tsv',('worker','module','declaration'),ds),('worker-build-evidence.tsv',('worker','commit','path','build_log','probe_log','probes'),ev),('whitespace.tsv',('commit','path','line'),white)]:
    with (board/name).open('w') as f:
        writer=csv.writer(f,delimiter='\t',lineterminator='\n');writer.writerow(head);writer.writerows(rows)
for w in chosen:
    rows=[r for r in ds if r[0]==w]
    (board/f'Axioms-{w}.lean').write_text('\n'.join([f'import {m}' for m in dict.fromkeys(r[1] for r in rows)]+['']+[f'#print axioms {r[2]}' for r in rows])+'\n')
print(f'Exact reviewed {len(cs)} commits, {len(bs)} paths, {len(ds)} imported public probes, {len(white)} recorded trailing-space lines.')
