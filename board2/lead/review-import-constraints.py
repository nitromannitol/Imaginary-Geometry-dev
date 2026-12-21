"""Find actual source-import cycles and same-file forward references for open nodes."""
from pathlib import Path
from collections import deque
import csv
import re
import subprocess
import sys

board = Path(__file__).resolve().parent
published = sys.argv[1]
root = Path.cwd()
candidate = subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
assert not subprocess.check_output(['git','status','--porcelain'],text=True).strip()
rows = list(csv.DictReader((board/published/'nodes.tsv').open(),delimiter='\t'))
assert len(rows)==367
nodes={r['node']:r for r in rows}
ranking={r['node']:int(r['open_descendants']) for r in csv.DictReader((board/published/'dependency-review.tsv').open(),delimiter='\t')}
sources={}
for p in [Path('IGBlueprint.lean'),*Path('IGBlueprint').rglob('*.lean')]:
    sources[str(p.with_suffix('')).replace('/','.')]=p.read_text()
graph={m:re.findall(r'^import (IGBlueprint(?:\.\S+)?)',s,re.M) for m,s in sources.items()}
def reachable(start):
    previous={start:None}; work=deque([start])
    while work:
        m=work.popleft()
        for dep in graph.get(m,[]):
            if dep not in previous:
                previous[dep]=m
                work.append(dep)
    return previous
cache={}
def module(r):return r['file'][:-5].replace('/','.')
def position(r):
    declaration=r['declaration'].split('.')[-1]
    match=re.search(r'(?m)^\s*(?:noncomputable )?theorem\s+(?:_root_\.IGBlueprint\.)?'+re.escape(declaration)+r'\b',sources[module(r)])
    assert match,(r['node'],r['file'])
    return match.start()
constraints=[]
for r in rows:
    if r['audit']!='open':continue
    target=module(r)
    for dep in r['uses'].split():
        if dep not in nodes:continue
        prev=nodes[dep]
        source=module(prev)
        if source==target:
            if position(prev)>position(r):
                constraints.append([r['node'],dep,r['audit'],prev['audit'],ranking[r['node']],'same-file forward declaration',source,source])
            continue
        if source not in cache:cache[source]=reachable(source)
        reach=cache[source]
        if target not in reach:continue
        path=[target]
        while path[-1]!=source:
            path.append(reach[path[-1]])
        path.reverse()
        constraints.append([r['node'],dep,r['audit'],prev['audit'],ranking[r['node']],'import cycle',source,' -> '.join(path)])
constraints.sort(key=lambda r:(-r[4],tuple(map(int,r[0].split('.'))),tuple(map(int,r[1].split('.')))))
out=board/'import-constraints'
out.mkdir(exist_ok=True)
with (out/f'{candidate[:8]}.tsv').open('w') as f:
    writer=csv.writer(f,delimiter='\t',lineterminator='\n')
    writer.writerow(['node','declared_input','node_audit','input_audit','open_descendants','constraint','input_module','import_path'])
    writer.writerows(constraints)
print('Published ledger',published,'candidate source graph',candidate,len(graph),'modules')
print('Direct constraints',len(constraints),'open nodes',len({r[0] for r in constraints}))
for r in constraints[:16]:
    print(r[0],r[1],r[4],r[5],r[7])
