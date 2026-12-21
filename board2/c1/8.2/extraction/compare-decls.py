"""Compare old/new declaration dumps: same names, kinds and type hashes, and the same value hashes for
definitions and opaques (theorem proof-term hash differences are reported as INFO); owners may change
only for names moved into N15_6Cut / N6_6PocketSpec, and only from N15_6Q / N6_6Pocket respectively."""
import sys
def load(p):
    # rows: OWNER <module> C <name> <kind> <type hash> <value hash>
    d={}
    for l in open(p):
        if not l.startswith('OWNER '): continue
        f=l.split()
        if len(f)!=7 or f[2]!='C': raise SystemExit('bad row: '+l)
        _,o,_,n,k,t,v=f
        d[n]=(k,t,v,o)
    return d
old,new=load(sys.argv[1]),load(sys.argv[2])
bad=[]
if set(old)!=set(new): bad.append(('names', sorted(set(old)^set(new))[:20]))
moved={'IGBlueprint.Lib.N15_6Q':'IGBlueprint.Lib.N15_6Cut','IGBlueprint.Lib.N6_6Pocket':'IGBlueprint.Lib.N6_6PocketSpec'}
nmoved=0
info=[]
for n in sorted(set(old)&set(new)):
    ko,to,vo,oo=old[n]; kn,tn,vn,on=new[n]
    if (ko,to)!=(kn,tn) or (ko!='thm' and vo!=vn): bad.append(('changed',n))
    elif ko=='thm' and vo!=vn: info.append(('thm-proof-hash',n))
    if oo!=on:
        if moved.get(oo)==on: nmoved+=1
        else: bad.append(('owner',n,oo,on))
print('old',len(old),'new',len(new),'moved',nmoved,'problems',len(bad),'info',len(info))
for i in info[:40]: print('INFO',i)
for b in bad[:40]: print(b)
sys.exit(1 if bad else 0)
