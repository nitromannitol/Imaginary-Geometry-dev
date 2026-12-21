import re,sys
from pathlib import Path
from collections import deque
wt=Path(sys.argv[1]); roots=[wt,wt/'.lake/packages/mathlib',wt/'.lake/packages/batteries',wt/'.lake/packages/aesop',wt/'.lake/packages/Qq',wt/'.lake/packages/Cli']
roots.extend(f for f in (wt/'ig').iterdir() if f.is_dir())
pattern=re.compile(r'^(?:(?:public |private |meta )*import)\s+([A-Za-z0-9_\.]+)')
def imports(f):
 s=f.read_text(); pos=0; out=[]
 while pos<len(s):
  if s[pos].isspace(): pos+=1;continue
  if s.startswith('--',pos):
   last=s.find('\n',pos);pos=len(s) if last<0 else last+1;continue
  if s.startswith('/-',pos):
   depth=1;pos+=2
   while depth and pos<len(s):
    if s.startswith('/-',pos): depth+=1;pos+=2
    elif s.startswith('-/',pos): depth-=1;pos+=2
    else: pos+=1
   continue
  last=s.find('\n',pos);last=len(s) if last<0 else last
  line=s[pos:last];m=pattern.match(line)
  if m:out.append(m.group(1));pos=last;continue
  if line.strip() in ['module','prelude']:pos=last;continue
  break
 return out
q=deque([(sys.argv[2],[])]);seen=set();missing=set()
while q:
 m,p=q.popleft()
 if m in seen:continue
 seen.add(m)
 if m.endswith('NamePowerVars') or m.endswith('NamePolyVars'): print(' -> '.join(p+[m]))
 f=next((r/(m.replace('.','/')+'.lean') for r in roots if (r/(m.replace('.','/')+'.lean')).exists()),None)
 if not f:missing.add(m);continue
 for a in imports(f):q.append((a,p+[m]))
print('seen',len(seen),'missing',len(missing)); print('\n'.join(sorted(missing)))
