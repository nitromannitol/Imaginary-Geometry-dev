from pathlib import Path
import csv
import re
import subprocess as sp

board = Path(__file__).resolve().parent
root = Path.cwd().parent.parent
team = board.parent.parent
logs = Path('/mnt/bigfiles/lean-coord-suna/teams/.lq/logs')
worker_dirs={'w1':'sol1','w2':'sol2','w3':'sol3','c1':'claude1','c2':'claude2','n1':'neon1'}
chosen={
 'w1':['2399d5a','cb88007','4511da3','9164092','0c99a79','14df6a3','87685c6'],
 'w2':['0f991e2','6f08993','d26869b'],
 'w3':['aed06a3','64e23e5','9bc062c'],
 'c1':['4bd11b46','c98dd516','cd367908'],
 'c2':['831a0b74','e12535ee','72ea652d','ee102656'],
 'n1':['d87fd1c'],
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
                batch='1457' if short in ('2399d5a','cb88007','4511da3') else '1506'
                directory=team/f'w1/queue-rebalance-{batch}/results'
                probe=directory/f'Audit-{stem}.log'
                built=directory/'ActualGroup.log'
                assert 'Build completed successfully' in built.read_text(),p
                evidence=records(probe.read_text())
            elif w=='w2':
                batch={'0f991e2':'20261220-195836','6f08993':'20261220-195955','d26869b':'20261220-200154','e0e48b5':'20261220-200510'}[short]
                directory=team/'w2/joined-verification'/batch
                probe=directory/f'{stem[5:]}.log'
                built=directory/'build.log'
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                assert f'{stem[5:]}\t0' in (directory/'results.tsv').read_text(),p
                evidence=records(probe.read_text())
            elif w=='w3':
                built=logs/(({'aed06a3':'1220-195758-2526595','64e23e5':'1220-200129-2540887','9bc062c':('1220-200419-2550995' if stem.endswith('StoppedComparison') else '1220-200700-2558885')}[short])+'-lean.log')
                probe=logs/(({'aed06a3':'1220-195857-2529478','64e23e5':'1220-200233-2543950','9bc062c':'1220-200806-2561962'}[short])+'-lean.log')
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                evidence=records(probe.read_text())
            elif w=='c1':
                built=logs/(({'4bd11b46':'1220-195408-2515283','c98dd516':'1220-200220-2543136','cd367908':'1220-200713-2559841'}[short])+'-lean.log')
                probe=logs/(({'4bd11b46':'1220-195759-2526743','c98dd516':'1220-200309-2545847','cd367908':'1220-200826-2562981'}[short])+'-lean.log')
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                evidence=records(probe.read_text())
            elif w=='n1':
                built=logs/(({'N14_3StrictClosed':'1220-165244-1954191','N14_3StrictGreenLimit':'1220-183458-2294984','N14_3StrictCoupling':'1220-193127-2448314'}.get(stem,'1220-193659-2466655'))+'-lean.log')
                probe=logs/'1220-200623-2557126-lean.log'
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                evidence=records(probe.read_text())
            else:
                built=probe=logs/(({'831a0b74':'1220-195550-2521233','e12535ee':'1220-195550-2521233','72ea652d':'1220-195907-2529891','ee102656':'1220-200846-2563587'}[short])+'-lean.log')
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
                assert w in ('w2','c2','n1') and selected,(p,locals_,selected)
                definitions=re.findall(r'(?m)^(?:noncomputable )?(?:def|abbrev|structure)\s+([^\s:{(]+)',src)
                assert all(name in definitions for name in missing),(p,missing)
                namespace={'w2':'IGBlueprint.Lib.N59_2','c2':'IGBlueprint.Lib.N6_4','n1':selected[0].rsplit('.',1)[0]}[w]
                selected.extend(namespace+'.'+name for name in missing)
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
