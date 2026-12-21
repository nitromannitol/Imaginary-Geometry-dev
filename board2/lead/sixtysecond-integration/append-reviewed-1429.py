from pathlib import Path
import csv
import re
import subprocess as sp
import sys

board = Path(__file__).resolve().parent
root = Path.cwd().parent.parent
logs = Path('/mnt/bigfiles/lean-coord-suna/teams/.lq/logs')
worker_dirs = {'w1':'sol1', 'w2':'sol2', 'w3':'sol3', 'c2':'claude2'}
chosen = {
 'w1':['47a2470'],
 'w2':['02db528'],
 'w3':['a3ffea8'],
 'c2':['70374b72','9ba1147d','72e17571','049da754','9528188d','eaf060f0','7f77458c'],
}

def git(repo,*args):
    return sp.check_output(['git','-C',str(repo),*args], text=True).strip()

pattern = re.compile(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",re.M)
standard = {'propext','Classical.choice','Quot.sound'}

def read_probes(log):
    records = pattern.findall(log)
    assert records
    assert all({a.strip() for a in ax.split(',') if a.strip()} <= standard for _,ax in records)
    return [name for name,_ in records]

c2logs = {name:(logs/f'{name}-lean.log').read_text() for name in ['1220-184222-2315948','1220-190114-2363812']}
worker_rows = []
commit_rows = []
blob_rows = []
patches = []
remote = dict((ref.rsplit('/',1)[1],sha) for sha,ref in (line.split() for line in git(Path.cwd(),'ls-remote','github',*[f'refs/heads/team/{w}' for w in chosen]).splitlines()))
for w, short_commits in chosen.items():
    repo = root/worker_dirs[w]/'lean'
    for short in short_commits:
        sha = git(repo,'rev-parse',short)
        sp.run(['git','-C',str(repo),'merge-base','--is-ancestor',sha,remote[w]],check=True)
        sp.run(['git','-C',str(repo),'diff','--check',sha+'^',sha],check=True)
        paths = git(repo,'diff-tree','--no-commit-id','--name-only','-r',sha).splitlines()
        commit_rows.append([w,sha,len(paths),0])
        patches.append((w,sha,sp.check_output(['git','-C',str(repo),'show','--binary','--format=fuller',sha])))
        for path in paths:
            assert path.startswith('IGBlueprint/Lib/') and path.endswith('.lean')
            assert not Path(path).exists()
            assert git(repo,'diff-tree','--no-commit-id','--diff-filter=A','--name-only','-r',sha,'--',path)==path
            blob_rows.append([sha,path,'0'*40,git(repo,'rev-parse',f'{sha}:{path}')])
            source = git(repo,'show',f'{sha}:{path}')
            assert not re.search(r'(?m)^\s*(?:axiom|sorry|admit)\b|\b(?:sorry|admit)\s*$',source)
            stem = Path(path).stem
            if w=='w1':
                evidence=read_probes((board.parent.parent/'w1/queue-rebalance-1426/results'/f'Audit-{stem}.log').read_text())
            elif w=='w2':
                evidence=read_probes((board.parent.parent/'w2/joined-verification/20261220-192353'/f'{stem[5:]}.log').read_text())
            elif w=='w3':
                evidence=read_probes((logs/'1220-191609-2402910-lean.log').read_text())
            else:
                probe=board.parent.parent/'c2/probes'/f'A_{stem}.lean'
                expected=re.findall(r'^#print axioms (\S+)$',probe.read_text(),re.M)
                matching = [log for log in c2logs.values() if f'=== probe rc 0 {probe}' in log]
                assert len(matching)==1,(stem,len(matching))
                entry=matching[0].split(f'=== probe rc 0 {probe}')[0].rsplit(f'=== probe {probe}',1)[1]
                evidence=read_probes(entry)
                assert evidence==expected,(stem,evidence,expected)
            decls=re.findall(r'(?m)^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+([^\s:{(]+)',source)
            selected = [d for d in evidence if any(d.endswith('.'+local) for local in decls)]
            assert len(selected)==len(decls),(stem,decls,selected)
            worker_rows.extend((w,path[:-5].replace('/','.'),d) for d in selected)

assert len(worker_rows)==71, len(worker_rows)
existing=list(csv.DictReader((board/'all-worker-public-declarations.tsv').open(),delimiter='\t'))
assert not ({r['declaration'] for r in existing}&{r[2] for r in worker_rows})
assert len({r[2] for r in worker_rows})==len(worker_rows)
for w,sha,patch in patches:
    (board/'patches'/f'{w}-{sha}.patch').write_bytes(patch)
for filename,rows in [('review-candidate-commits.tsv',commit_rows),('review-virtual-blobs.tsv',blob_rows),('all-worker-public-declarations.tsv',worker_rows)]:
    with (board/filename).open('a') as fp:
        csv.writer(fp,delimiter='\t',lineterminator='\n').writerows(rows)
for w in chosen:
    rows=[r for r in existing if r['worker']==w]+[dict(zip(('worker','module','declaration'),r)) for r in worker_rows if r[0]==w]
    imports=list(dict.fromkeys(r['module'] for r in rows))
    names=list(dict.fromkeys(r['declaration'] for r in rows))
    (board/f'Axioms-{w}.lean').write_text('\n'.join([f'import {m}' for m in imports]+['']+[f'#print axioms {d}' for d in names])+ '\n')
print(f'Added {len(commit_rows)} reviewed commits, {len(blob_rows)} paths, {len(worker_rows)} public declarations.')
