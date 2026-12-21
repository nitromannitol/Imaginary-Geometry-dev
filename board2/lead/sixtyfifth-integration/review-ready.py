from pathlib import Path
import csv
import re
import subprocess as sp

board = Path(__file__).resolve().parent
root = Path.cwd().parent.parent
team = board.parent.parent
logs = Path('/mnt/bigfiles/lean-coord-suna/teams/.lq/logs')
worker_dirs={'w1':'sol1','w3':'sol3','c2':'claude2'}
chosen={
 'w1':['aa51e7e','52c0a22','a88808d','56bd985','7c88553','9587b6d','1eff494'],
 'w3':['6a544f4','6f6c72f'],
 'c2':['d790c6bb','267378cf','068e751e'],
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
            root_proof = p=='IGBlueprint/S15Shore.lean' and w=='w3' and short=='6f6c72f'
            assert root_proof or (p.startswith('IGBlueprint/Lib/') and p.endswith('.lean') and not Path(p).exists()),p
            parent=git(Path.cwd(),'rev-parse',f'HEAD:{p}') if root_proof else next((r[3] for r in reversed(bs) if r[1]==p),'0'*40)
            if parent=='0'*40:
                assert git(repo,'diff-tree','--no-commit-id','--diff-filter=A','--name-only','-r',sha,'--',p)==p
            else:
                assert root_proof or (w=='c2' and short=='267378cf' and p.endswith('N6_4IntChart.lean'))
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
                batch='1513' if short in ('aa51e7e','52c0a22','a88808d') else '1520' if short in ('56bd985','7c88553') else '1526'
                directory=team/f'w1/queue-rebalance-{batch}/results'
                probe=directory/f'Audit-{stem}.log'
                built=directory/'ActualGroup.log'
                assert 'Build completed successfully' in built.read_text(),p
                evidence=records(probe.read_text())
            elif w=='w3':
                build_id={'N15_4StoppedLanding':'1220-201036-2570226','N15_4ActualTransfer':'1220-201351-2576191','N15_4Complete':'1220-201846-2586930','S15Shore':'1220-201924-2597185'}[stem]
                probe_id={'N15_4StoppedLanding':'1220-201243-2576195','N15_4ActualTransfer':'1220-201600-2586936','N15_4Complete':'1220-202543-2613991','S15Shore':'1220-202543-2613991'}[stem]
                built=logs/(build_id+'-lean.log');probe=logs/(probe_id+'-lean.log')
                assert f'Built {p[:-5].replace("/",".")}' in built.read_text(),p
                evidence=records(probe.read_text())
            else:
                built=probe=logs/(('1220-201419-2580825' if short=='d790c6bb' else '1220-202038-2600122')+'-lean.log')
                probefile=team/'c2/probes'/f'A_{stem}.lean'
                log=probe.read_text()
                assert f'Built IGBlueprint.Lib.{stem}' in log,p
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
                assert w in ('w2','c2','n1') and selected,(p,locals_,selected)
                definitions=re.findall(r'(?m)^(?:noncomputable )?(?:def|abbrev|structure)\s+([^\s:{(]+)',src)
                assert all(name in definitions for name in missing),(p,missing)
                namespace={'w2':'IGBlueprint.Lib.N59_2','c2':'IGBlueprint.Lib.N6_4','n1':selected[0].rsplit('.',1)[0]}[w]
                selected.extend(namespace+'.'+name for name in missing)
                print('Additional explicit lead definition probes',p,missing)
            assert len(selected)==len(locals_),(p,locals_,selected)
            module=p[:-5].replace('/','.')
            if w=='c2' and short=='267378cf':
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
