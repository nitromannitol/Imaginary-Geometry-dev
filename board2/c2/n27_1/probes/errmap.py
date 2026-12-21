#!/usr/bin/env python3
"""igc-c2: map Lean diagnostics on C_N27_1.lean back to drafts/N27_1*.lean:line, with the enclosing
declaration. usage: errmap.py <build log> [C_N27_1.map] [drafts dir]. Board-only; reads files only."""
import re, sys, os, collections
log = sys.argv[1]
here = os.path.dirname(os.path.abspath(__file__))
mp_path = sys.argv[2] if len(sys.argv) > 2 else os.path.join(here, 'C_N27_1.map')
ddir = sys.argv[3] if len(sys.argv) > 3 else os.path.join(here, '..', 'drafts')
mp = {}
for l in open(mp_path):
    a, m, o = l.rstrip('\n').split('\t'); mp[int(a)] = (m, int(o))
decl_re = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|instance)\s+([^\s:({\[]+)")
srcs = {}
def decl_of(m, o):
    if m not in srcs: srcs[m] = open(os.path.join(ddir, m + '.lean')).read().splitlines()
    for i in range(o - 1, -1, -1):
        mm = decl_re.match(srcs[m][i])
        if mm: return mm.group(1)
    return '?'
pat = re.compile(r'C_N27_1\.lean:(\d+):(\d+): (error|warning)(?:\([^)]*\))?: ?(.*)')
per = collections.Counter(); out = []
lines = open(log, errors='replace').read().splitlines()
for k, l in enumerate(lines):
    mm = pat.search(l)
    if not mm or mm.group(3) != 'error': continue
    a = int(mm.group(1)); msg = mm.group(4)
    if not msg and k + 1 < len(lines): msg = lines[k + 1].strip()
    if a in mp:
        m, o = mp[a]; d = decl_of(m, o); per[m] += 1
        out.append(f'{m}.lean:{o}:{mm.group(2)} [{d}] {msg[:160]}')
    else:
        out.append(f'C_N27_1.lean:{a} (probe/axiom line) {msg[:160]}')
print('\n'.join(out))
print('--- errors per draft:', dict(per.most_common()))
