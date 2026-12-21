from pathlib import Path
from collections import deque
import re
roots=[Path('.'),*Path('ig').glob('*'),*Path('ig/interacting_sle/vendor').glob('*'),*Path('.lake/packages').glob('*')]
cache={}
def imports(s):
 depth=0; out=[]; i=0
 while i<len(s):
  if s.startswith('/-',i): depth+=1;i+=2;continue
  if s.startswith('-/',i) and depth: depth-=1;i+=2;continue
  if depth: i+=1;continue
  if s.startswith('--',i):
   i=s.find('\n',i)
   if i<0:break
  j=s.find('\n',i)
  if j<0:j=len(s)
  line=s[i:j].strip()
  if line:
   m=re.match(r'(?:(?:public|private|meta) )*import\s+(\S+)',line)
   if m:out.append(m.group(1))
   elif line not in ['module','prelude']:break
  i=j+1
 return out
def deps(n):
 if n not in cache:
  rel=n.replace('.','/')+'.lean'
  cache[n]=next((imports((r/rel).read_text(errors='ignore')) for r in roots if (r/rel).is_file()),[])
 return cache[n]
def bfs(start, cuts):
 prev={start:None};q=deque([start])
 while q:
  a=q.popleft()
  for b in deps(a):
   if b not in prev and b not in cuts:prev[b]=a;q.append(b)
 return prev
def path(prev,n):
 p=[]
 while n is not None:p.append(n);n=prev[n]
 return ' -> '.join(reversed(p))
start='IGBlueprint.Lib.N25_5BankComplete'
target='IGBlueprint.Lib.MathlibAll'
cuts=set()
for k in range(15):
 prev=bfs(start,cuts)
 print('cuts',cuts,'closure',len(prev),flush=True)
 if target not in prev:
  for n in ['Mathlib.Tactic.Ring.NamePolyVars','Mathlib.Tactic.Ring.NamePowerVars']:
   if n in prev:print(path(prev,n),flush=True)
  break
 p=path(prev,target)
 print(p,flush=True)
 names=p.split(' -> ')
 # select first non-bank import
 nonbank=next(n for n in names[1:] if not n.startswith('IGBlueprint.Lib.N25_5'))
 cuts.add(nonbank)
