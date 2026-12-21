#!/usr/bin/env python3
"""igc-c2: concatenate the board N27_1* drafts (dependency order) into one probe file that imports only
existing tree modules, followed by the #print axioms lines of A_N27_1.lean. Board-only: never writes the tree.
usage: mkcombined.py <drafts dir> <A_N27_1.lean> <out.lean>"""
import os, re, sys
ddir, probe, out = sys.argv[1:4]
mods = {}
for f in sorted(os.listdir(ddir)):
    if f.startswith('N27_1') and f.endswith('.lean'):
        mods[f[:-5]] = open(os.path.join(ddir, f)).read()
deps, ext = {}, []
for m, s in mods.items():
    deps[m] = []
    for line in s.splitlines():
        mm = re.match(r'^import\s+(\S+)\s*$', line)
        if not mm: continue
        tgt = mm.group(1)
        if tgt.startswith('IGBlueprint.Lib.N27_1'):
            name = tgt.split('.')[-1]
            if name not in mods: sys.exit(f'missing draft {name} imported by {m}')
            deps[m].append(name)
        elif tgt not in ext:
            ext.append(tgt)
order, seen = [], set()
def visit(m, stack=()):
    if m in seen: return
    if m in stack: sys.exit(f'cycle at {m}')
    for d in deps[m]: visit(d, stack + (m,))
    seen.add(m); order.append(m)
for m in sorted(mods): visit(m)
body = []
nimp = len(ext)
cur = nimp + 2  # import lines, then one blank line; next line number is nimp + 2
lmap = []       # (combined line, module, original line)
for m in order:
    src = mods[m].splitlines()
    kept = [(i + 1, l) for i, l in enumerate(src) if not re.match(r'^import\s', l)]
    block = [f'-- ===== {m} =====', 'section'] + [l for _, l in kept] + ['end', '']
    for j, (oi, _) in enumerate(kept):
        lmap.append((cur + 2 + j, m, oi))
    body.append('\n'.join(block))
    cur += len(block)
axl = [l for l in open(probe).read().splitlines() if l.startswith('#print axioms')]
with open(out[:-5] + '.map', 'w') as fm:
    fm.write(''.join(f'{a}\t{b}\t{c}\n' for a, b, c in lmap))
assert all(not l.startswith('example') for l in open(probe).read().splitlines()), 'harness examples belong in drafts/N27_1Harness.lean'
with open(out, 'w') as fh:
    fh.write('\n'.join(f'import {e}' for e in ext) + '\n\n' + '\n'.join(body) + '\n'.join(axl) + '\n')
print('order:', ' '.join(order)); print('external imports:', len(ext), 'axiom lines:', len(axl))
