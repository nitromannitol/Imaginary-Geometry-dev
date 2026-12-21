from pathlib import Path
import csv,os,collections,re,sys
out=Path(__file__).parent
if len(sys.argv)>1:out=out/sys.argv[1]
bp=Path(os.environ['O']).parent/'blueprint'
def read(p):return list(csv.DictReader(p.open(),delimiter='\t'))
nodes=read(bp/'nodes.tsv')
idx={r['node']:r for r in read(bp/'lean-statements.tsv')}
assert len(nodes)==len(idx)==len(set(r['id'] for r in nodes))==367
audit=out/'audit.txt'
ax={}; holes=collections.defaultdict(list); proven=set(); modulo={}
if audit.exists():
 for line in audit.read_text().splitlines():
  if line.startswith('A '):
   _,n,*a=line.split();ax[n]=' '.join(a)
  if line.startswith('S '):
   _,n,c,m=line.split();holes[n].append(c)
 proven=set((out/'proved.txt').read_text().split())
 modulo={l.split()[0]:' '.join(l.split()[1:]) for l in (out/'modulo.txt').read_text().splitlines()}
 assert set(ax)=={r['Lean'] for r in nodes}
 assert not proven.intersection(modulo)
frozen=out/('frozen.log' if len(sys.argv)>1 else 'baseline-frozen.log')
filled={l.split()[-1] for l in frozen.read_text().splitlines() if l.startswith(('IGBlueprint.n','proved '))} if frozen.exists() else set()
state=collections.Counter()
with (out/'nodes.tsv').open('w') as f,(out/'named-external.tsv').open('w') as g:
 w=csv.writer(f,delimiter='\t',lineterminator='\n'); e=csv.writer(g,delimiter='\t',lineterminator='\n')
 w.writerow('node level declaration title file uses owner text audit axioms open_carriers reviewed_externals'.split())
 e.writerow(['node','reviewed_externals'])
 for r in nodes:
  i=r['id']; n=r['Lean']; item=idx[i]; deps=r['uses'].split()
  assert item['declaration']==n and set(deps)<=idx.keys()
  owner='w1' if i.startswith('20.') or i in ('21.1','21.3') else 'w2' if i in ('30.1','30.2','4.5','4.6') else 'w3' if i in ('29.1','14.1','14.3','14.4','29.2','23.1','27.5','28.2','28.3') else 'lead'
  status='strict' if n in proven else 'modulo' if n in modulo else 'open' if ax else 'pending'
  state[status]+=1
  w.writerow([i,r['level'],n,item['title'],item['Lean file'].split('../lean/')[-1],r['uses'],owner,('filled' if n in filled else 'placeholder') if frozen.exists() else 'pending',status,ax.get(n,''),' '.join(holes[n]),modulo.get(n,'')])
  if n in modulo:e.writerow([i,modulo[n]])
print(state,sum(len(r['uses'].split()) for r in nodes),'edges')
