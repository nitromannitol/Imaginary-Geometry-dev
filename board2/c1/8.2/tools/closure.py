import re,sys,os
root=sys.argv[1]; boards=sys.argv[2]
def path(m):
    p=os.path.join(root,*m.split('.'))+'.lean'
    if os.path.exists(p): return p
    b=os.path.join(boards,m.split('.')[-1]+'.lean')
    if m.startswith('IGBlueprint.Lib.N8_2') and os.path.exists(b): return b
    return None
cache={}
def imps(m):
    if m in cache: return cache[m]
    p=path(m); r=[]
    if p:
        for line in open(p):
            mm=re.match(r'\s*import\s+(\S+)',line)
            if mm: r.append(mm.group(1))
    cache[m]=r; return r
def closure(m):
    seen=set(); st=[m]; par={}
    while st:
        x=st.pop()
        for y in imps(x):
            if y.startswith('IGBlueprint') and y not in seen:
                seen.add(y); par[y]=x; st.append(y)
    return seen,par
for m in sys.argv[3:]:
    s,par=closure(m)
    bad=sorted(x for x in s if re.match(r'IGBlueprint\.S\d',x))
    print(m, 'S-files:', bad[:6])
    if bad:
        x=bad[0]; chain=[x]
        while x in par and par[x]!=m: x=par[x]; chain.append(x)
        print('   via', ' <- '.join(chain[:8]))
print('--- S08/S09/S07 membership')
for m in sys.argv[3:]:
    s,par=closure(m)
    hit=[x for x in ['IGBlueprint.S07','IGBlueprint.S08','IGBlueprint.S09'] if x in s]
    if hit:
        x=hit[0]; chain=[x]
        while x in par and par[x]!=m: x=par[x]; chain.append(x)
        print(m, hit, 'via', ' <- '.join(chain))
    else: print(m, 'clean')
