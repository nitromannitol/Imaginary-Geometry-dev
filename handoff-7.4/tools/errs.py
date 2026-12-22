#!/usr/bin/env python3
"""errs.py MODULE [-n maxlines] [-g goallines] [-f from] [-t to] [-h hyps-regex]: compact list of errors of the last dev run"""
import re,sys,argparse
ap=argparse.ArgumentParser(add_help=False)
ap.add_argument('m');ap.add_argument('-n',type=int,default=14);ap.add_argument('-g',type=int,default=8)
ap.add_argument('-f',type=int,default=0);ap.add_argument('-t',type=int,default=10**9);ap.add_argument('-H',default=None);ap.add_argument('-w',type=int,default=230)
a=ap.parse_args()
p='/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/c6/dev/out/%s.log'%a.m
msgs=[];cur=None
for l in open(p,errors='replace'):
    l=l.rstrip('\n')
    m=re.match(r'^(\S+\.lean):(\d+):(\d+): (error|warning|info)(\([^)]*\))?: ?(.*)',l)
    if not m:
        q=re.match(r'^(error|warning|info): (\S+\.lean):(\d+):(\d+): ?(.*)',l)
        if q: m=re.match(r'^(\S+):(\d+):(\d+): (error|warning|info)(\([^)]*\))?: ?(.*)','%s:%s:%s: %s: %s'%(q[2],q[3],q[4],q[1],q[5]))
    if m:
        cur=[int(m[2]),int(m[3]),m[4],[m[6]]];msgs.append(cur)
    elif cur: cur[3].append(l)
k=0
for L,C,s,b in msgs:
    if s!='error' or not a.f<=L<=a.t: continue
    k+=1
    print(f'@@ {L}:{C}')
    # split head and goals
    head=[];goal=[];ing=False;hy=[]
    for x in b:
        if x.startswith('⊢'): ing=True
        elif ing and (x=='' or x.startswith('case ')): ing=False
        if ing: goal.append(x)
        elif re.match(r'^[^\s:]+( [^\s:]+)* : ',x) and head and a.H is None: pass
        elif a.H and re.match(r'^[^\s:]+( [^\s:]+)* : ',x):
            if re.search(a.H,x): hy.append(x)
        else: head.append(x)
    for x in head[:a.n]: print('  '+x[:a.w])
    for x in hy: print('  H '+x[:a.w])
    for x in goal[:a.g]: print('  '+x[:a.w])
print('errors shown',k)
