from pathlib import Path
import csv
import re
import subprocess as sp

board = Path(__file__).resolve().parent
root = Path.cwd().parent.parent
team = board.parent.parent
logs = Path('/mnt/bigfiles/lean-coord-suna/teams/.lq/logs')
worker_dirs={'w1':'sol1','w3':'sol3','c1':'claude1','c2':'claude2'}
chosen={
 'w1':['cd3e980','e67d9b1','d5a44d1','6b7c84e','058a575','8a3d6d9','acb25de','9b656c1','6e966b0'],
 'w3':['bcf85d8'],
 'c1':['b9ba9c40','e0e58c92','e6a73b7d'],
 'c2':['72cf3efa','9c8422ed','74f92c71','4a801ff2','16c9c50c','6c90d551','ef1c292a','7be6ea39'],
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
            root_proof = False
            revise = w=='w1' and short=='d5a44d1' and p.endswith('N22_1BufferedCollar.lean')
            assert root_proof or revise or (p.startswith('IGBlueprint/Lib/') and p.endswith('.lean') and not Path(p).exists()),p
            parent=git(Path.cwd(),'rev-parse',f'HEAD:{p}') if root_proof or revise else next((r[3] for r in reversed(bs) if r[1]==p),'0'*40)
            if parent=='0'*40:
                assert git(repo,'diff-tree','--no-commit-id','--diff-filter=A','--name-only','-r',sha,'--',p)==p
            else:
                assert root_proof or revise or (w=='c2' and short=='16c9c50c' and p.endswith('N6_4IntFresh.lean'))
                assert git(repo,'rev-parse',f'{sha}^:{p}')==parent
            bs.append([sha,p,parent,git(repo,'rev-parse',f'{sha}:{p}')])
            src=git(repo,'show',f'{sha}:{p}')
            if root_proof:
                prior=Path(p).read_text().rstrip()
                normalized=src.replace('import IGBlueprint.Lib.N15_4Complete\nimport IGBlueprint.Lib.N4_1ExperimentEquivActual\n','')
                prefix,tail=prior.rsplit('  sorry\n',1)
                assert normalized.startswith(prefix) and normalized.endswith(tail)
            else:assert not re.search(r'(?m)^\s*(?:axiom|sorry|admit)\b|\b(?:sorry|admit)\s*$',src),p
            stem=Path(p).stem
            if w=='w1':
                batch='1531' if short in ('cd3e980','e67d9b1') else '1535' if short in ('d5a44d1','6b7c84e') else '1538' if short in ('058a575','8a3d6d9') else '1541' if short=='acb25de' else '1546'
                directory=team/f'w1/queue-rebalance-{batch}/results'
                probe=directory/f'Audit-{stem}.log'
                built=directory/'ActualGroup.log'
                assert 'Build completed successfully' in built.read_text(),p
                evidence=records(probe.read_text())
            elif w=='w3':
                built=logs/'1220-203428-2639558-lean.log'
                probe=logs/'1220-203616-2644436-lean.log'
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                evidence=records(probe.read_text())
            elif w=='c1':
                built=logs/(({'b9ba9c40':'1220-203144-2629818','e0e58c92':'1220-203807-2649626','e6a73b7d':'1220-204722-2679112'}[short])+'-lean.log')
                probe=logs/(({'b9ba9c40':'1220-203225-2631845','e0e58c92':'1220-204122-2661639','e6a73b7d':'1220-204753-2680906'}[short])+'-lean.log')
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                evidence=records(probe.read_text())
            else:
                built=probe=logs/(({'72cf3efa':'1220-202938-2624806','9c8422ed':'1220-203155-2630352','74f92c71':'1220-203155-2630352','4a801ff2':'1220-203628-2644908','16c9c50c':'1220-203628-2644908','6c90d551':'1220-204358-2669525','ef1c292a':'1220-204723-2679213','7be6ea39':'1220-204723-2679213'}[short])+'-lean.log')
                probefile=team/'c2/probes'/f'A_{stem}.lean'
                if short=='16c9c50c':
                    probe=logs/'1220-204358-2669525-lean.log'
                log=probe.read_text()
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                assert f'=== probe rc 0 {probefile}' in log,p
                evidence=records(log.split(f'=== probe rc 0 {probefile}')[0].rsplit(f'=== probe {probefile}',1)[1])
                assert evidence==re.findall(r'^#print axioms (\S+)$',probefile.read_text(),re.M),p
            locals_=re.findall(r'(?m)^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+([^\s:{(]+)',src)
            if root_proof:locals_=['n15_4']
            selected=[d for d in evidence if any(d.endswith('.'+name) for name in locals_)]
            missing=[name for name in locals_ if not any(d.endswith('.'+name) for d in selected)]
            # Actual worker theorem probes may already transitively check a
            # definition in their types. Enumerate every public definition
            # explicitly for the lead's imported check too.
            if missing:
                assert w in ('w2','c2','n1','c1') and selected,(p,locals_,selected)
                definitions=re.findall(r'(?m)^(?:noncomputable )?(?:def|abbrev|structure)\s+([^\s:{(]+)',src)
                assert all(name in definitions for name in missing),(p,missing)
                namespace={'w2':'IGBlueprint.Lib.N59_2','c2':'IGBlueprint.Lib.N6_4','n1':selected[0].rsplit('.',1)[0],'c1':selected[0].rsplit('.',1)[0]}[w]
                selected.extend(namespace+'.'+name for name in missing)
                print('Additional explicit lead definition probes',p,missing)
            assert len(selected)==len(locals_),(p,locals_,selected)
            module=p[:-5].replace('/','.')
            if w=='c2' and short=='16c9c50c':
                ds=[r for r in ds if r[1]!=module]
            ds.extend((w,module,name) for name in selected)
            ev.append((w,sha,p,str(built),str(probe),len(selected)-len(missing)))
assert len(ds)==len({x[2] for x in ds})
for w,sha,patch in patches:
    (board/'patches'/f'{w}-{sha}.patch').write_bytes(patch)
for name,head,rows in [('review-candidate-commits.tsv',('worker','commit','paths','diff_check'),cs),('review-virtual-blobs.tsv',('commit','path','parent_blob','new_blob'),bs),('all-worker-public-declarations.tsv',('worker','module','declaration'),ds),('worker-build-evidence.tsv',('worker','commit','path','build_log','probe_log','probes'),ev),('whitespace.tsv',('commit','path','line'),white)]:
    with (board/name).open('w') as f:
        writer=csv.writer(f,delimiter='\t',lineterminator='\n');writer.writerow(head);writer.writerows(rows)
for w in worker_dirs:
    rows=[r for r in ds if r[0]==w]
    (board/f'Axioms-{w}.lean').write_text('\n'.join([f'import {m}' for m in dict.fromkeys(r[1] for r in rows)]+['']+[f'#print axioms {r[2]}' for r in rows])+'\n')
print(f'Exact reviewed {len(cs)} commits, {len(bs)} paths, {len(ds)} imported public probes, {len(white)} recorded trailing-space lines.')
