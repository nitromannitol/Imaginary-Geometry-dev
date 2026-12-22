# Writes frontier-audit/tasks/7.4/NN-*.md. Run from the worktree root: python3 ../../board2/c6/dev/cards.py
# Statements and outlines are copied from the sources, so rerun it after a repair changes a statement.
import re,os
OUT='../../frontier-audit/tasks/7.4/'
LIB='IGBlueprint/Lib/N7_4%s.lean'
def load(m): return open(LIB%m).read().split('\n')
def decl(L,name):
    for i,l in enumerate(L):
        if re.match(r'(private |noncomputable )*(theorem|lemma|def|structure|abbrev) '+re.escape(name)+r'(?![\w\'])',l):
            j=i
            while j<len(L)-1:
                s=L[j].rstrip()
                if s.endswith(':= by') or s.endswith(' where') or re.search(r':=\s*$',s) and not re.match(r'\s*(let|have) ',L[j]): break
                if re.search(r':= \S',s) and not re.match(r'\s*(let|have) ',L[j]) and j>i: break
                j+=1
            if L[j].rstrip().endswith(' where') :
                while j+1<len(L) and L[j+1].strip(): j+=1
            e=i+1
            while e<len(L) and not re.match(r'(private |noncomputable )*(theorem|lemma|def|structure|abbrev|instance|end) ',L[e]): e+=1
            return i,j,e
    raise SystemExit('no '+name)
def outline(L,i,e):
    r=[]
    for k in range(i,e):
        s=L[k]
        if re.match(r' {2,6}-- \S',s): r.append(f'- l.{k+1}: '+s.strip()[3:].replace('!','').strip()[:240])
    return r
def card(nn,slug,mod,names,needs,state,route,lemmas,traps,done='',outl=()):
    L=load(mod); t=[f'# 7.4/{nn} · {slug}','',f'File `{LIB%mod}` ({len(L)-1} lines). Requires: {needs}.','',f'**State.** {state}','']
    if names:
        t+=['## Statements (exact, copied from the file)','','```lean']
        for n in names:
            i,j,e=decl(L,n); t+=L[i:j+1]+['']
        t+=['```','']
    t+=['## Route','']+route+['']
    for n in outl:
        i,j,e=decl(L,n); o=outline(L,i,e)
        if o: t+=[f'Outline of `{n}` (comments of the proof; line numbers of today):','']+o+['']
    t+=['## Useful lemmas','']+lemmas+['','## Traps','']+traps+['']
    t+=['## Done when','',done or f'`errs.py {mod}` shows 0 errors after `dev.sh {mod}`, no `sorry`, then the acceptance steps of PLAN.md.','']
    open(OUT+f'{nn}-{slug}.md','w').write('\n'.join(t))
    print(nn,slug,len(t))
exec(open('../../board2/c6/dev/cards_data.py').read())
