from pathlib import Path
import csv
import re
import subprocess as sp

board = Path(__file__).resolve().parent
root = Path.cwd().parent.parent
team = board.parent.parent
logs = Path('/mnt/bigfiles/lean-coord-suna/teams/.lq/logs')
worker_dirs={'w1':'sol1','w3':'sol3','c1':'claude1','c2':'claude2','n1':'neon1'}
chosen={
 'w1':['3c74a6b','30e16ea','507e2a9','76ddb03','5fc56c5','284d8cb','ab827c8'],
 'w3':['4c52118','9477b59','188a1c3','9f30ec4'],
 'c1':['1121e030','387e5e39'],
 'c2':['763f7c1b','e34e1204','fb466092'],
 'n1':['9bc6bcb5'],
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
            revise = (w=='c2' and short=='763f7c1b' and p.endswith('N6_4IntNext.lean')) or (w=='w3' and short=='9477b59' and Path(p).stem in {'N3_2Orders','N3_2Joint','N3_2Coupling','N3_2Invariance'})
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
                batch={'3c74a6b':'1550','30e16ea':'1552','507e2a9':'1555','76ddb03':'1558','5fc56c5':'1558','284d8cb':'1601','ab827c8':('1605' if stem=='N22_1FixedSeamTransport' else '1607')}[short]
                directory=team/f'w1/queue-rebalance-{batch}/results'
                probe=directory/f'Audit-{stem}.log'
                built=directory/f'Build-{stem}.log' if short=='284d8cb' or (short=='ab827c8' and stem!='N22_1FixedSeamTransport') else directory/'ActualGroup.log'
                assert 'Build completed successfully' in built.read_text(),p
                evidence=records(probe.read_text())
            elif w=='w3':
                built=logs/({'N3_2Orders':'1220-205036-2692346','N3_2Joint':'1220-205331-2700638','N3_2Coupling':'1220-205036-2692346','N3_2Invariance':'1220-205331-2700638','N3_2StrictReduction':'1220-205331-2700638','N3_2ActualRight':'1220-205331-2700638','N3_2ZhanEuler':'1220-205331-2700638','N3_2ActualConditional':'1220-210113-2723651','N3_2ActualLeftCover':'1220-210113-2723651','N3_2ActualOrder':'1220-204453-2673005','N3_2ActualField':'1220-204746-2680357','N3_2ActualHolder':'1220-204830-2682702','N3_2ActualFree':'1220-204830-2682702'}[stem]+'-lean.log')
                probe=logs/('1220-204919-2686393-lean.log' if short=='4c52118' else '1220-210203-2725617-lean.log')
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                evidence=records(probe.read_text())
            elif w=='c1':
                built=logs/('1220-205550-2708857-lean.log' if short=='1121e030' else '1220-210258-2727962-lean.log')
                probe=logs/('1220-205626-2710779-lean.log' if short=='1121e030' else '1220-210326-2729302-lean.log')
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                evidence=records(probe.read_text())
            elif w=='n1':
                built=logs/({'N14_3StrictBdryExt':'1220-201525-2585022','N14_3StrictMeanLimitDet':'1220-205021-2691404'}[stem]+'-lean.log')
                probe=logs/'1220-211132-2751695-lean.log'
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                evidence=records(probe.read_text())
                import hashlib
                hashes={'N14_3StrictBdryExt':'d40e37e7a227493baa78ba801eba9be33cc2c2ef542f8336554f8cc9d37b17aa','N14_3StrictMeanLimitDet':'955bc2187663bda504bb58c93f08ed0e95350d552ec48fb250158364deeb0e7a'}
                assert hashlib.sha256(sp.check_output(['git','-C',str(repo),'show',f'{sha}:{p}'])).hexdigest()==hashes[stem]
            else:
                built=probe=logs/(({'763f7c1b':'1220-205422-2702685','e34e1204':'1220-205422-2702685','fb466092':'1220-205625-2710649'}[short])+'-lean.log')
                probefile=team/'c2/probes'/f'A_{stem}.lean'
                log=probe.read_text()
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                assert f'=== probe rc 0 {probefile}' in log,p
                evidence=records(log.split(f'=== probe rc 0 {probefile}')[0].rsplit(f'=== probe {probefile}',1)[1])
                assert evidence==re.findall(r'^#print axioms (\S+)$',probefile.read_text(),re.M),p
            locals_=re.findall(r'(?m)^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+([^\s:{(]+)',src)
            if w=='w3' and revise:
                before=git(repo,'show',f'{sha}^:{p}')
                decl=r'(?m)^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+([^\s:{(]+)'
                old=set(re.findall(decl,before))
                assert old<=set(locals_)
                # Require exact old theorem statement text with whitespace normalized.
                for old_name in old:
                    pattern=r'(?ms)^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+'+re.escape(old_name)+r'(?=\s|[(:]).*? :='
                    h0=re.search(pattern,before);h1=re.search(pattern,src)
                    assert h0 and h1 and ' '.join(h0.group().split())==' '.join(h1.group().split()),(p,old_name)
                locals_=[name for name in locals_ if name not in old]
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
