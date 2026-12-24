#!/usr/bin/env python3
"""Writes IGBlueprintAudit/<Pair>/{Challenge,Solution}.lean and comparator.json from rows.tsv (count.lean).
The Challenge copies, under their own names, exactly the declarations the statement uses, with the namespace, open,
variable and option lines of their files, and imports Mathlib only.  usage: python3 -I gen_audit.py WORKTREE"""
import collections, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
V = os.path.dirname(os.path.dirname(os.path.dirname(HERE))) + '/verify/lean-5d46'
OUT = sys.argv[1]
ROOTS = [OUT, V] + [V + '/ig/' + d for d in sorted(os.listdir(V + '/ig'))]
def path(m):
    p = m.replace('.', '/') + '.lean'
    for b in ROOTS:
        if os.path.exists(b + '/' + p): return b + '/' + p
rows = [l.rstrip('\n').split('\t') for l in open(HERE + '/rows.tsv')]
rows += [l.rstrip('\n').split('\t') for l in open(HERE + '/rows_audit.tsv')]
IMPORTS = {}
def imports(m):
    if m not in IMPORTS:
        IMPORTS[m] = [x for x in re.findall(r'^(?:public\s+)?import\s+(?:all\s+)?(\S+)', open(path(m)).read(), re.M) if path(x)]
    return IMPORTS[m]
def order(ms):
    seen, out = set(), []
    for root in sorted(ms):
        stack = [(root, iter(imports(root)))] if root not in seen else []
        seen.add(root)
        while stack:
            m, it = stack[-1]
            n = next(it, None)
            if n is None: stack.pop(); out.append(m)
            elif n not in seen: seen.add(n); stack.append((n, iter(imports(n))))
    return [m for m in out if m in ms]

SCOPE = re.compile(r'(namespace|end|section|noncomputable section|public section|open|variable|universe|set_option|attribute|'
                   r'notation|local notation|scoped notation|local |prefix|infix|infixl|infixr|postfix|macro_rules|macro|'
                   r'syntax|mutual|include|omit|local instance)\b')
def depth_at_start(lines):
    d, out = 0, []
    for l in lines:
        out.append(d)
        i = 0
        while i < len(l):
            if l.startswith('/-', i): d += 1; i += 2
            elif d and l.startswith('-/', i): d -= 1; i += 2
            elif not d and l.startswith('--', i): break
            else: i += 1
    return out

def namespaces_of(text):
    st, seen = [], set()
    for l in text.split('\n'):
        g = re.match(r'(namespace|section|end)\b\s*(\S*)', l)
        if not g: continue
        if g[1] == 'end':
            if st: st.pop()
        else:
            st.append(g[2] if g[1] == 'namespace' else '')
            if g[1] == 'namespace':
                parts = '.'.join(x for x in st if x).split('.')
                seen |= {'.'.join(parts[:i]) for i in range(1, len(parts) + 1)}
    return seen

def extract(m, used):
    """the used line ranges of module m with its scoping commands; every block closed at the end"""
    lines = open(path(m)).read().split('\n')
    dep = depth_at_start(lines)
    keep, i = [], 0
    while i < len(lines):
        if i + 1 in used:
            keep.append(lines[i]); i += 1; continue
        if dep[i] == 0 and SCOPE.match(lines[i]):
            keep.append(lines[i]); i += 1
            while i < len(lines) and lines[i][:1] in (' ', '\t') and lines[i].strip() and i + 1 not in used:
                keep.append(lines[i]); i += 1
            continue
        if keep and keep[-1] != '': keep.append('')
        i += 1
    stack = []
    for l, d in zip(keep, depth_at_start(keep)):
        if d: continue
        g = re.match(r'(namespace|section|noncomputable section|public section|mutual|end)\b\s*(\S*)', l)
        if not g: continue
        if g[1] == 'end':
            if stack: stack.pop()
        else: stack.append(g[2] if g[1] in ('namespace', 'section') else '')
    keep += ['end ' + n if n else 'end' for n in reversed(stack)]
    return keep

def tidy(lines):
    """drop blocks which hold no declaration"""
    quiet = re.compile(r'\s*$|(open|set_option|variable|universe|omit|include)\b')
    changed = True
    while changed:
        changed = False
        for i, l in enumerate(lines):
            g = re.match(r'(namespace|section|noncomputable section)\b\s*(\S*)', l)
            if not g: continue
            j = i + 1
            while j < len(lines) and quiet.match(lines[j]): j += 1
            if j < len(lines) and re.match(r'end\b', lines[j]):
                del lines[i:j + 1]; changed = True; break
    out = []
    for l in lines:
        if l.strip() or (out and out[-1].strip()): out.append(l)
    return out

PROJECT_NS = set()
def fix_opens(text, declared_so_far):
    """an `open` of a project namespace which the copy does not declare is dropped"""
    def ok(n): return n not in PROJECT_NS or n in declared_so_far
    out = []
    for l in text.split('\n'):
        g = re.match(r'open(\s+scoped)?\s+([^()]*?)(\s+in)?$', l)
        if g:
            names = [n for n in g[2].split() if ok(n)]
            if not names: continue
            l = 'open' + (g[1] or '') + ' ' + ' '.join(names) + (g[3] or '')
        out.append(l)
    return '\n'.join(out)

HEAD = '''set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint
'''
def statement(module, name):
    t = open(path(module)).read()
    i = re.search(rf'^theorem {name}\b', t, re.M).start()
    j = t.index(':= by', i)
    return t[i + len(f'theorem {name}'):j].rstrip()

PAIRS = {
 # pairs with a hand-written Solution.lean: statements are read from it (module None)
 'II1_1': ('Imaginary Geometry II, Theorem 1.1: reversibility of SLE_κ(ρ₁;ρ₂), for 0 < κ < 4 and for κ = 4.',
           [('ii_1_1_below_four', None, None, ''), ('ii_1_1_at_four', None, None, '')]),
 'III1_1': ('Imaginary Geometry III, Theorem 1.1: reversibility of SLE_κ′ for κ′ in (4,8).',
            [('iii_1_1', None, None, '')]),
 'IV1_2': ('Imaginary Geometry IV, Theorem 1.2: the path is a function of the field.', [('iv_1_2', None, None, '')]),
 'IV1_20': ('Imaginary Geometry IV, Theorem 1.20: reversibility of whole-plane SLE.', [('iv_1_20', None, None, '')]),
 'IV1_16_19': ('Imaginary Geometry IV, Theorems 1.16 and 1.19: space-filling SLE and its time reversal.',
               [('iv_1_16_19_forms', None, None, ''), ('iv_1_16_19_reversal', None, None, ''),
                ('iv_1_16_19_graph', None, None, '')]),
}
for m in {r[2] for r in rows}: PROJECT_NS |= namespaces_of(open(path(m)).read())
for pair, (title, thms) in PAIRS.items():
    used = collections.defaultdict(set)
    for root, mode, m, a, b, *_ in rows:
        if mode == 'full' and root.split('.')[-1] in [t[2] or t[0] for t in thms] and a != '0':
            used[m] |= set(range(int(a), int(b) + 1))
    body, declared = [], set()
    for m in order(set(used)):
        t = '\n'.join(tidy(extract(m, used[m])))
        declared |= namespaces_of(t)
        t = '\n'.join(tidy(fix_opens(t, declared).split('\n')))
        rel = os.path.relpath(path(m), OUT if path(m).startswith(OUT + '/') else V)
        body.append(f'/-! ### From `{rel}` -/\n\nsection\n\n{t.strip()}\n\nend\n')
    names = [f'IGBlueprintAudit.{t[0]}' for t in thms]
    intro = f'''/-! # {title}

This file imports Mathlib only. The definitions below are copied, under their own names, from the files named in the
headings: exactly the declarations which the statement uses. The comparator checks that each of them is identical to the
one the proof is checked against. The theorem{"s are" if len(thms) > 1 else " is"} at the end.
-/
'''
    ch = 'import Mathlib\n\n' + intro + '\nset_option autoImplicit false\n\n' + '\n'.join(body) + '\n/-! ## The statement -/\n\n' + HEAD
    hand = thms[0][1] is None
    so = '' if hand else ''.join(f'import {t[1]}\n' for t in thms) + f'\n/-! Proof of the statement{"s" if len(thms) > 1 else ""} of `Challenge.lean` from the library. -/\n\n' + HEAD
    if hand:
        so = open(f'{OUT}/IGBlueprintAudit/{pair}/Solution.lean').read()
        defs = so[so.index('/-! ## Statement definitions'):so.index('/-! ## Lemmas for the proofs')]
        sts = [t.split(' := by\n')[0] for t in re.split(r'^(?=theorem )', so[so.index('/-! ## Theorems'):], flags=re.M)[1:]]
        assert len(sts) == len(thms)
        ch += '\n' + defs.strip() + '\n' + ''.join(f'\n{t} := by\n  sorry\n' for t in sts)
    for new, module, old, args in ([] if hand else thms):
        st = statement(module, old)
        ch += f'\ntheorem IGBlueprintAudit.{new}{st} := by\n  sorry\n'
        so += f'\ntheorem IGBlueprintAudit.{new}{st} :=\n  {("IGBlueprint." + old + " " + args).strip()}\n'
    d = f'{OUT}/IGBlueprintAudit/{pair}'
    os.makedirs(d, exist_ok=True)
    open(d + '/Challenge.lean', 'w').write(ch)
    if not hand: open(d + '/Solution.lean', 'w').write(so)
    q = ', '.join(f'"{n}"' for n in names)
    open(d + '/comparator.json', 'w').write(f'''{{
  "challenge_module": "IGBlueprintAudit.{pair}.Challenge",
  "solution_module": "IGBlueprintAudit.{pair}.Solution",
  "theorem_names": [{q}],
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "enable_nanoda": true
}}
''')
    print(pair, 'modules', len(used), 'lines', ch.count('\n'))
