from pathlib import Path
import csv
import re
import subprocess as sp

board = Path(__file__).resolve().parent
root = Path.cwd().parent.parent
team = board.parent.parent
logs = Path('/mnt/bigfiles/lean-coord-suna/teams/.lq/logs')
worker_dirs={'w1':'sol1','w2':'sol2','w3':'sol3','c1':'claude1','c2':'claude2'}
chosen={
 'w1':['7179533','ef58dfb','c0d8e10','9bd497c','12a5045','c0eacdc','e74475d','194ad74','91e6709','3853eff','0020a90'],
 'w2':['22abef0','4cfa5aa','32e0192','e45be0b','0c8adad','78aaaa4','eba2732','fc3c92a'],
 'w3':['4300f4d','3e9a95f','5e2a703','cbbfdf6','dcdac0d','b7bbd6e','2ab5a0a'],
 'c1':['0a0ba819','a1480de2','3f2b966b'],
 'c2':['ad732cfd','df35d74a','83b2eb23','15aa56d6','d5c216e2'],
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
            revise = (w=='w1' and (short=='3853eff' or (short=='9bd497c' and p.endswith('N22_1AbsoluteLaw.lean')))) or (w=='c2' and short=='763f7c1b' and p.endswith('N6_4IntNext.lean')) or (w=='w3' and short=='9477b59' and Path(p).stem in {'N3_2Orders','N3_2Joint','N3_2Coupling','N3_2Invariance'})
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
                normalized=src.replace('import IGBlueprint.Lib.N15_4Complete\nimport IGBlueprint.Lib.N4_1ExperimentEquivActual\n','')
                prefix,tail=prior.rsplit('  sorry\n',1)
                assert normalized.startswith(prefix) and normalized.endswith(tail)
            else:assert not re.search(r'(?m)^\s*(?:axiom|sorry|admit)\b|\b(?:sorry|admit)\s*$',src),p
            stem=Path(p).stem
            if w=='w1':
                batch={'7179533':'1612','ef58dfb':'1617','c0d8e10':'1621','9bd497c':'1628','12a5045':'1636','c0eacdc':'1640','e74475d':'1644','194ad74':'1644','91e6709':'1648','3853eff':'1652','0020a90':'1656'}[short]
                directory=team/f'w1/queue-rebalance-{batch}/results'
                probe=directory/f'Audit-{stem}.log'
                built=directory/'ActualGroup.log'
                if (directory/f'Build-{stem}.log').exists(): built=directory/f'Build-{stem}.log'
                assert 'Build completed successfully' in built.read_text(),p
                import hashlib
                h=hashlib.sha256(sp.check_output(['git','-C',str(repo),'show',f'{sha}:{p}'])).hexdigest()
                assert h+'  '+p in (directory.parent/'hashes.txt').read_text(),p
                assert p+': OK' in (directory/'hashes.log').read_text(),p
                evidence=records(probe.read_text())
            elif w=='w2':
                batch={'22abef0':'211205','4cfa5aa':'211720','32e0192':'212150','e45be0b':'212850','0c8adad':'213430','78aaaa4':'213840','eba2732':'214510','fc3c92a':'215140'}[short]
                directory=team/f'w2/terminal-verification/20261220-{batch}'
                leaf=stem[len('N62_4'):] 
                built=directory/f'{leaf}-build.log'
                probe=(team/'w2/terminal-verification/20261220-211720/Overshoot.log' if leaf=='Overshoot' else directory/f'{leaf}.log')
                assert 'Build completed successfully' in built.read_text(),p
                evidence=records(probe.read_text())
                import hashlib
                source_hash=hashlib.sha256(sp.check_output(['git','-C',str(repo),'show',f'{sha}:{p}'])).hexdigest()
                assert source_hash in (directory/('sources.sha256' if (directory/'sources.sha256').exists() else 'source.sha256')).read_text(),p
            elif w=='w3':
                built=logs/({'N3_2ContactClosed':'1220-210308-2728283','N3_2ActualBranchPath':'1220-210522-2735864','N3_2PasteOfCover':'1220-210747-2741541','N3_2ActualLeft':'1220-210747-2741541','N3_2ActualBoth':'1220-210856-2744351','N3_2ActualClose':'1220-211439-2761518','N3_2ZhanDeriv':'1220-210522-2735864','N3_2ZhanODE':'1220-211045-2749512','N3_2ZhanEquation':'1220-211045-2749512','N3_2ZhanBounds':'1220-211045-2749512','N3_2ZhanLimit':'1220-211439-2761518','N3_2ActualNoArc':'1220-211628-2766901','N3_2RelativeProper':'1220-212557-2797346','N3_2ZhanEndpoint':'1220-211719-2768905','N3_2ZhanMartAlgebra':'1220-211719-2768905','N3_2ZhanDrift':'1220-212056-2781289','N3_2ZhanV':'1220-212251-2787726','N3_2ZhanUniform':'1220-212557-2797346','N3_2ZhanGap':'1220-212632-2799039','N3_2ContactArc':'1220-212846-2805016','N3_2BranchShore':'1220-213127-2813243','N3_2BranchDriven':'1220-213337-2819502','N3_2UnionLocal':'1220-213440-2822925','N3_2UnionMarks':'1220-214255-2848379','N3_2UnionKernel':'1220-215319-2880711','N3_2ZhanVDeriv':'1220-213539-2825581','N3_2ZhanAxis':'1220-213913-2837180','N3_2ZhanDensity':'1220-214255-2848379','N3_2ZhanSmooth':'1220-215319-2880711'}[stem]+'-lean.log')
                probe=logs/('1220-215646-2890088-lean.log' if short in ('dcdac0d','b7bbd6e','2ab5a0a') else ('1220-212711-2800685-lean.log' if short in ('5e2a703','cbbfdf6') else '1220-211543-2764655-lean.log'))
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                evidence=records(probe.read_text())
            elif w=='c1':
                built=logs/({'0a0ba819':'1220-211139-2751991-lean.log','a1480de2':'1220-212040-2780662-lean.log','3f2b966b':'1220-213031-2811102-lean.log'}[short])
                probe=logs/({'0a0ba819':'1220-211212-2753211-lean.log','a1480de2':'1220-212104-2781740-lean.log','3f2b966b':'1220-213202-2814924-lean.log'}[short])
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                evidence=records(probe.read_text())
            else:
                built=probe=logs/(({'ad732cfd':'1220-211138-2751896','df35d74a':'1220-211603-2765615','83b2eb23':'1220-212112-2782538','15aa56d6':'1220-212737-2802027','d5c216e2':'1220-213927-2837654'}[short])+'-lean.log')
                probefile=team/'c2/probes'/f'A_{stem}.lean'
                log=probe.read_text()
                assert f'Built IGBlueprint.Lib.{stem}' in built.read_text(),p
                assert f'=== probe rc 0 {probefile}' in log,p
                evidence=records(log.split(f'=== probe rc 0 {probefile}')[0].rsplit(f'=== probe {probefile}',1)[1])
                assert evidence==re.findall(r'^#print axioms (\S+)$',probefile.read_text(),re.M),p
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
                    assert h0 and h1 and ' '.join(h0.group().split())==' '.join(h1.group().split()),(p,old_name)
                if w=='w3': locals_=[name for name in locals_ if name not in old]
            if root_proof:locals_=['n15_4']
            selected=[d for d in evidence if any(d.endswith('.'+name) for name in locals_)]
            missing=[name for name in locals_ if not any(d.endswith('.'+name) for d in selected)]
            # Actual worker theorem probes may already transitively check a
            # definition in their types. Enumerate every public definition
            # explicitly for the lead's imported check too.
            if missing:
                assert w in ('w2','c2','n1','c1') and selected,(p,locals_,selected)
                definitions=re.findall(r'(?m)^(?:noncomputable )?(?:def|abbrev|structure)\s+([^\s:{(]+)',src)
                assert w=='c2' or all(name in definitions for name in missing),(p,missing)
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
