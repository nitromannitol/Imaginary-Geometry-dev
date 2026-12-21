"""Report declared dependencies separately from proof carriers in a finished audit."""
from pathlib import Path
import csv,sys,collections
D=Path(__file__).resolve().parent
root=D/sys.argv[1]
def read(p):return list(csv.DictReader(p.open(),delimiter='\t'))
N={r['node']:r for r in read(root/'nodes.tsv')}
assert len(N)==367 and all(r['audit'] in {'strict','modulo','open'} for r in N.values())
edges={k:r['uses'].split() for k,r in N.items()}
idx={r['declaration']:k for k,r in N.items()}
assert sum(map(len,edges.values()))==2576
ext={r['theorem']:r for r in read(D/'external-register.tsv')}
assert len(ext)==len(read(D/'external-register.tsv'))
mod={r['node']:set(r['reviewed_externals'].split()) for r in read(root/'named-external.tsv')}
assert set(mod)=={k for k,r in N.items() if r['audit']=='modulo'}
assert set(idx)=={s.split()[1] for s in (root/'audit.txt').read_text().splitlines() if s.startswith('A ')}
inverse={k:[] for k in N}
for k,v in edges.items():
 for i in v:inverse[i].append(k)
def reach(x):
 todo=list(inverse[x]); seen=set()
 while todo:
  v=todo.pop()
  if v not in seen: seen.add(v);todo.extend(inverse[v])
 assert x not in seen,x
 return seen
front=[]
with (root/'dependency-review.tsv').open('w') as f,(root/'named-citations.tsv').open('w') as g:
 w=csv.writer(f,delimiter='\t',lineterminator='\n')
 e=csv.writer(g,delimiter='\t',lineterminator='\n')
 w.writerow(['node','audit','owner','title','open_declared_inputs','modulo_declared_inputs','direct_users','open_descendants','actual_holes','actual_externals'])
 e.writerow(['node',*next(iter(ext.values())).keys()])
 for k,r in N.items():
  open_dep=[i for i in edges[k] if N[i]['audit']=='open']
  named=[i for i in edges[k] if N[i]['audit']=='modulo']
  holes=r['open_carriers'].split()
  refs=set(holes)&set(ext)
  if k in mod:
   assert set(holes)==refs==mod[k]
   for name in sorted(refs):
    item=ext[name]
    assert item['verdict']=='MATCHES' and item['author']!=item['reviewer'] and item['arxiv locator']
    e.writerow([k,*item.values()])
  n=sum(N[x]['audit']=='open' for x in reach(k))
  if not open_dep and r['audit']=='open':front.append((n,k,r['owner'],named))
  w.writerow([k,r['audit'],r['owner'],r['title'],' '.join(open_dep),' '.join(named),' '.join(inverse[k]),n,
     ' '.join(idx.get(i,i) for i in holes if i not in refs),' '.join(sorted(refs))])
print('367 nodes 2576 edges, named citations',sum(map(len,mod.values())))
print('Open nodes without open direct blueprint inputs, ranked by number of open descendants')
print(sorted(front,reverse=True))
