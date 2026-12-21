"""Review the newly verified 59.2 root and its exact dependency repair."""
from pathlib import Path
import csv
import hashlib
import re
import subprocess as sp

board=Path(__file__).resolve().parent
repo=Path.cwd().parent.parent/'sol2/lean'
wboard=board.parent.parent/'w2'
verification=wboard/'root-verification/20261220-201219'
helper=wboard/'joined-verification/20261220-200510'
commits=['e0e48b5','e31cf29','6230908']
standard={'propext','Classical.choice','Quot.sound'}
def git(*args,src=repo):
    return sp.check_output(['git','-C',str(src),*args],text=True).strip()
def gitb(*args,src=repo):
    return sp.check_output(['git','-C',str(src),*args])
assert not git('status','--porcelain',src=Path.cwd())
remote=git('ls-remote','github','refs/heads/team/w2',src=Path.cwd()).split()[0]
expected_hashes=dict((p,h) for h,p in (l.split() for l in (verification/'sources.sha256').read_text().splitlines()))
rows=[];decls=[];builds=[];patches=[];virtual={}
for short in commits:
    sha=git('rev-parse',short)
    sp.run(['git','-C',str(repo),'merge-base','--is-ancestor',sha,remote],check=True)
    sp.run(['git','-C',str(repo),'diff','--check',sha+'^',sha],check=True)
    paths=git('diff-tree','--no-commit-id','--name-only','-r',sha).splitlines()
    patches.append((sha,paths,gitb('show','--binary','--format=fuller',sha)))
    for p in paths:
        path=Path(p)
        src=gitb('show',f'{sha}:{p}')
        assert hashlib.sha256(src).hexdigest()==expected_hashes[p]
        after=git('rev-parse',f'{sha}:{p}')
        before=git('rev-parse',f'{sha}^:{p}') if path.exists() else '0'*40
        assert before==(git('rev-parse',f'HEAD:{p}',src=Path.cwd()) if path.exists() else '0'*40)
        stem=path.stem
        mod=p[:-5].replace('/','.')
        if short=='6230908':
            assert p=='IGBlueprint/S59Deck.lean'
            prior=path.read_text()
            normalized=src.decode().replace('import IGBlueprint.Lib.N59_2DeckRead\nimport IGBlueprint.Lib.N59_2CrosscutActual\nimport IGBlueprint.Lib.N59_2JoinedCalibration\n','')
            prefix,suffix=prior.split('  sorry\n')
            assert normalized.startswith(prefix) and normalized.endswith(suffix)
            probe=verification/'root-axioms.log'
            build=verification/'root-build.log'
            assert 'Build completed successfully' in build.read_text()
            selected=['IGBlueprint.n59_2']
        else:
            assert p.startswith('IGBlueprint/Lib/N59_2')
            assert not re.search(r'(?m)^\s*(?:axiom|sorry|admit)\b|\b(?:sorry|admit)\s*$',src.decode())
            probe=(helper/'JoinedCalibration.log' if short=='e0e48b5' else verification/f'{stem[5:]}.log')
            build=(helper/'build.log' if short=='e0e48b5' else wboard/'root-verification/20261220-201025/root-build.log')
            assert f'Built {mod}' in build.read_text()
            if short=='e31cf29':
                old_names=re.findall(r'(?m)^(?:noncomputable )?(?:theorem|lemma|def|abbrev)\s+([^\s:{(]+)',path.read_text())
                new_names=re.findall(r'(?m)^(?:noncomputable )?(?:theorem|lemma|def|abbrev)\s+([^\s:{(]+)',src.decode())
                assert set(old_names)<=set(new_names)
            selected=['IGBlueprint.Lib.N59_2.'+n for n in re.findall(r'(?m)^(?:noncomputable )?(?:theorem|lemma|def|abbrev)\s+([^\s:{(]+)',src.decode())]
        vals=re.findall(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",probe.read_text(),re.M)
        assert vals and all(set(ax.split(', '))<=standard for _,ax in vals)
        assert set(n for n,_ in vals)<=set(selected),(p,vals,selected)
        missing=set(selected)-{n for n,_ in vals}
        assert not missing or missing=={'IGBlueprint.Lib.N59_2.mobiusSphere'},(p,selected,vals)
        rows.append((sha,p,before,after))
        decls.extend(('w2',mod,n) for n in selected)
        builds.append(('w2',sha,p,str(build),str(probe),len(vals)))
        virtual[mod]=src.decode()
assert len(rows)==6
# Check the actual closed import graph of S59Deck, using replacement
# blobs rather than current source wherever needed. Detect cycles.
seen=set(); visiting=set()
def visit(m):
    assert m not in visiting,f'cycle at {m}'
    if m in seen:return
    visiting.add(m)
    s=virtual[m] if m in virtual else Path(m.replace('.','/')+'.lean').read_text()
    for d in re.findall(r'^import (IGBlueprint(?:\.\S+)?)',s,re.M):visit(d)
    visiting.remove(m);seen.add(m)
visit('IGBlueprint.S59Deck')
assert 'IGBlueprint.S73Changes' not in seen
print('Root closure',len(seen),'local modules; no cycles or S73Changes.')
for sha,paths,patch in patches:
    (board/'patches'/f'w2-{sha}.patch').write_bytes(patch)
for name,data in [('review-candidate-commits.tsv',[('w2',sha,len(paths),0) for sha,paths,_ in patches]),('review-virtual-blobs.tsv',rows),('all-worker-public-declarations.tsv',decls),('worker-build-evidence.tsv',builds)]:
    with (board/('root59-'+name)).open('w') as f:
        csv.writer(f,delimiter='\t',lineterminator='\n').writerows(data)
print('Exact 59.2 root review PASS',len(rows),'paths',len(decls),'public strict results')
