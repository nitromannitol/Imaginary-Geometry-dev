from pathlib import Path
import csv
import re
import subprocess as sp

board = Path(__file__).resolve().parent
root = Path.cwd().parent.parent
team = board.parent.parent
logs = Path('/mnt/bigfiles/lean-coord-suna/teams/.lq/logs')
worker_dirs={'w1':'sol1','w2':'sol2','w3':'sol3','n1':'neon1','c2':'claude2','c1':'claude1'}
chosen={
 'w1':['8f28909','3994903'],
 'w2':['7bfdb3c'],
 'w3':[],
 'n1':[],
 'c2':['8706ae1e','12724489'],
 'c1':[],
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
            root_proof = w=='n1' and short=='40c5a8a' and p=='IGBlueprint/S14.lean'
            revise = (w=='w1' and ((short=='8bbf419' and p.endswith('N22_1ReverseAbsoluteExit.lean')) or (short=='9dbdef2' and p.endswith('N22_1RelativeEndpoint.lean')))) or (w=='c2' and short=='98674a9f' and p.endswith('N6_4FieldPull.lean')) or (w=='w3' and short=='da8be1a' and p.endswith('N3_2VisitPhysical.lean'))
            assert root_proof or revise or (p.startswith('IGBlueprint/Lib/') and p.endswith('.lean') and not Path(p).exists()),p
            parent=next((r[3] for r in reversed(bs) if r[1]==p),None)
            if parent is None: parent=git(Path.cwd(),'rev-parse',f'HEAD:{p}') if root_proof or revise else '0'*40
            if parent=='0'*40:
                assert git(repo,'diff-tree','--no-commit-id','--diff-filter=A','--name-only','-r',sha,'--',p)==p
            else:
                assert root_proof or revise or (w=='c2' and short=='16c9c50c' and p.endswith('N6_4IntFresh.lean'))
                assert git(repo,'rev-parse',f'{sha}^:{p}')==parent
            bs.append([sha,p,parent,git(repo,'rev-parse',f'{sha}:{p}')])
            src=git(repo,'show',f'{sha}:{p}')
            if root_proof:
                prior=Path(p).read_text().rstrip()
                expected=prior.replace('import IGBlueprint.Lib.N14_3Yu','import IGBlueprint.Lib.N14_3Strict').replace('  exact Lib.N14_3.n14_3_of_yu','  exact Lib.N14_3Strict.n14_3_strict')
                assert expected==src,(p,'root proof/import comparison')
            else:assert not re.search(r'(?m)^\s*(?:axiom|sorry|admit)\b|\b(?:sorry|admit)\s*$',src),p
            stem=Path(p).stem
            if w=='w1':
                batch={'f60440a':'1700','8bbf419':'1705','2f34c0d':'1705','57f8a81':'1710','f97d4b3':'1710','3f3c106':'1710','51afac3':'1715','9dbdef2':'1715','2584ed8':'1715','f957401':'1715','e228a68':'1730','2e2a9db':'1730','e01bd52':'1740','866955c':'1740','5e4050a':'1755','f767d5d':'1805','3c5a95b':'1805','b53a037':'1810','d7ba788':'1818','8f28909':'1828','3994903':'1832'}[short]
                directory=team/f'w1/queue-rebalance-{batch}/results'
                probe=directory/f'Audit-{stem}.log'
                built=directory/('VerifiedSubset.log' if short in ('5e4050a','f767d5d','3c5a95b','b53a037','d7ba788','8f28909','3994903') else 'ActualGroup.log')
                if (directory/f'Build-{stem}.log').exists(): built=directory/f'Build-{stem}.log'
                assert 'Build completed successfully' in built.read_text(),p
                import hashlib
                h=hashlib.sha256(sp.check_output(['git','-C',str(repo),'show',f'{sha}:{p}'])).hexdigest()
                assert any(line.split()[0]==h and (line.split()[1]==p or line.split()[1].endswith('/'+p)) for line in (directory.parent/'hashes.txt').read_text().splitlines()),p
                assert p+': OK' in (directory/'hashes.log').read_text(),p
                evidence=records(probe.read_text())
            elif w=='w2':
                batch={'1e28657':'215710','4eee935':'220250','60e09b9':'220842','7ba4c7b':'222914','939ff4c':'223642','c17e4ed':'224534','d1e9d61':'225506','45a7b50':'230241','e033810':'230922','bb1ec6f':'231450','7bfdb3c':'232428'}[short]
                directory=team/f'w2/terminal-verification/20261220-{batch}'
                leaf=stem[len('N62_4'):]
                built=directory/f'{leaf}-build.log'
                probe=directory/f'{leaf}.log'
                assert 'Build completed successfully' in built.read_text(),p
                evidence=records(probe.read_text())
                import hashlib
                source_hash=hashlib.sha256(sp.check_output(['git','-C',str(repo),'show',f'{sha}:{p}'])).hexdigest()
                assert source_hash in (directory/('sources.sha256' if (directory/'sources.sha256').exists() else 'source.sha256')).read_text(),p
            elif w=='w3':
                built=logs/({'N3_2UnionHolders':'1220-215847-2896630','N3_2ZhanFirstExit':'1220-215847-2896630','N3_2ZhanODEVector':'1220-215847-2896630','N3_2ZhanCrossDrift':'1220-215847-2896630','N3_2ZhanPositive':'1220-220153-2904588','N3_2ZhanClip':'1220-220404-2913275','N3_2UnionCollar':'1220-220404-2913275','N3_2GeneratedPath':'1220-221845-2953481','N3_2ZhanComparator':'1220-220845-2929822','N3_2ZhanGapDifference':'1220-221845-2953481','N3_2BankInverse':'1220-223649-2994030','N3_2CompleteVersion':'1220-223036-2981578','N3_2VisitPhysical':'1220-223649-2994030','N3_2BankDomain':'1220-224031-3004752','N3_2LocalBoundary':'1220-224031-3004752','N3_2VisitEnd':'1220-224642-3020154','N3_2ZhanVectorStable':'1220-224642-3020154','N3_2HistoryCurve':'1220-225446-3038006','N3_2ObservablePocket':'1220-225446-3038006','N3_2RuleLocal':'1220-230138-3054035','N3_2PocketTower':'1220-230138-3054035','N3_2ZhanLaunchDrift':'1220-230138-3054035','N3_2ZhanFiniteSolution':'1220-230811-3075010','N3_2ZhanVectorRead':'1220-230811-3075010','N3_2BankLevel':'1220-231537-3092467','N3_2MarkedPocketMean':'1220-231537-3092467'}[stem]+'-lean.log')
                if short=='da8be1a': built=logs/'1220-224031-3004752-lean.log'
                probe=logs/('1220-232135-3107363-lean.log' if short=='4d8422d' else ('1220-220728-2925511-lean.log' if short=='7513b8f' else ('1220-222218-2962710-lean.log' if short=='00fdbd6' else ('1220-223803-2998687-lean.log' if short=='e28896f' else ('1220-224319-3010881-lean.log' if short=='da8be1a' else ('1220-224951-3027866-lean.log' if short=='b5d59b2' else ('1220-225829-3046853-lean.log' if short=='a925009' else ('1220-230523-3065940-lean.log' if short=='5e4fa15' else '1220-231145-3083187-lean.log'))))))))
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                evidence=records(probe.read_text())
            elif w=='c1':
                built=logs/({'N62_4ChartLawCode':'1220-220109-2903825','N62_4ChartLawJet':'1220-220324-2910203','N62_4ChartLawParseval':'1220-220622-2921946','N62_4ChartLawCompose':'1220-220726-2925402','N62_4ChartLawSquare':'1220-221939-2955868','N62_4ChartLawRoomMap':'1220-223947-3002845','N62_4ChartLawRoom':'1220-224700-3020899','N6_3DomOpen':'1220-225349-3035672','N62_4ChartLawReal':'1220-230245-3056718'}[stem]+'-lean.log')
                probe=logs/('1220-225149-3031156-lean.log' if short=='0b4e4449' else '1220-230335-3059685-lean.log')
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                final=(logs/'1220-224700-3020899-lean.log').read_text()
                assert 'Built IGBlueprint.Lib.N62_4ChartLawRoom' in final and 'Build completed successfully' in final
                evidence=records(probe.read_text())
                assert len(evidence)==(110 if short=='0b4e4449' else 8)
            elif w=='c2':
                built=logs/({'N6_4FieldPull':'1220-215951-2900095','N6_4FieldObs':'1220-220255-2907264','N6_4FieldCorr':'1220-220459-2917020','N6_4MissJ':'1220-220255-2907264','N6_4CapCover':'1220-220459-2917020','N6_4OffWin':'1220-221547-2946733','N6_4Compare':'1220-222908-2978335','N6_4Pow':'1220-225450-3038335','N6_4LensMap':'1220-230452-3064561','N6_4LensArg':'1220-232236-3110212','N6_4LensChart':'1220-233628-3145207'}[stem]+'-lean.log')
                probe=built if short in ('c436b8fe','badd09a1','8706ae1e','12724489') else logs/'1220-223913-3001965-lean.log'
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                evidence=records(probe.read_text())
                assert git(repo,'rev-parse',f'{sha}:{p}')==git(repo,'rev-parse',f'12724489:{p}'),p
            elif w=='n1':
                built=logs/'1220-230251-3057033-lean.log'
                probe=logs/'1220-230513-3065578-lean.log'
                target='IGBlueprint.S14' if root_proof else 'IGBlueprint.Lib.N14_3Strict'
                assert f'Built {target}' in built.read_text() and 'Build completed successfully (22316 jobs)' in built.read_text(),p
                evidence=records(probe.read_text())
                assert len(evidence)==10
                import hashlib
                assert hashlib.sha256(sp.check_output(['git','-C',str(repo),'show',f'{sha}:{p}'])).hexdigest()==('50e08d21fe57cc620af34dc79818acb7e5cf51434aabc4486107046c64ad44e8' if root_proof else 'e493f6d4b1b3a1c3aab75dfae76ed243f8be296ac69b22aedc1d6308264fc742')
            locals_=re.findall(r'(?m)^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+([^\s:{(]+)',src)
            if revise:
                before=git(repo,'show',f'{sha}^:{p}')
                decl=r'(?m)^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+([^\s:{(]+)'
                old=set(re.findall(decl,before))
                assert old<=set(locals_)
                # Require exact old theorem statement text with whitespace normalized.
                for old_name in old:
                    pattern=r'(?ms)^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+'+re.escape(old_name)+r'(?=\s|[(:]).*? :='
                    h0=re.search(pattern,before);h1=re.search(pattern,src)
                    if w=='c2' and old_name=='exists_pair_coupling':
                        assert h0 and h1 and h0.group().replace('J.map Prod.snd ≪ paired k v','J.map Prod.snd = paired k v')==h1.group(),(p,old_name)
                    else:
                        assert h0 and h1 and ' '.join(h0.group().split())==' '.join(h1.group().split()),(p,old_name)
                if w=='w3': locals_=[name for name in locals_ if name not in old]
            if root_proof:locals_=['n14_3']
            selected=[d for d in evidence if any(d.endswith('.'+name) for name in locals_)]
            missing=[name for name in locals_ if not any(d.endswith('.'+name) for d in selected)]
            # Actual worker theorem probes may already transitively check a
            # definition in their types. Enumerate every public definition
            # explicitly for the lead's imported check too.
            if missing:
                assert w in ('w2','c2','n1','c1') and selected,(p,locals_,selected)
                definitions=re.findall(r'(?m)^(?:noncomputable )?(?:def|abbrev|structure)\s+([^\s:{(]+)',src)
                assert w=='c2' or all(name in definitions for name in missing) or (w=='c1' and p.endswith('N62_4ChartLawRoom.lean') and missing==['measurable_weight']) or (w=='n1' and short=='40c5a8a'),(p,missing)
                namespace={'w2':selected[0].rsplit('.',1)[0],'c2':'IGBlueprint.Lib.N6_4','n1':selected[0].rsplit('.',1)[0],'c1':selected[0].rsplit('.',1)[0]}[w]
                selected.extend(namespace+'.'+name for name in missing)
                print('Additional explicit lead definition probes',p,missing)
            assert len(selected)==len(locals_),(p,locals_,selected)
            module=p[:-5].replace('/','.')
            ds.extend((w,module,name) for name in selected)
            ev.append((w,sha,p,str(built),str(probe),len(selected)-len(missing)))
ds=list(dict.fromkeys(ds))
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
