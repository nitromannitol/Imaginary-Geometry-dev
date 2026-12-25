#!/usr/bin/env python3
"""After the build: prints the axioms of every declaration which the README or one of its detail files in docs/ names
with a link to its Lean file, and fails unless each rests on the three standard axioms of Lean alone."""
import re, subprocess, sys

STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}

PAGES = ['README.md', 'docs/PART-IV.md', 'docs/DIFFERENCES.md', 'docs/NODES.md']
readme = ''
for page in PAGES:
    with open(page, encoding='utf-8') as f:
        readme += f.read() + '\n'
modules, names = set(), []
link = r"\[`([A-Za-z_][A-Za-z0-9_'.]*)`\]\((?:\.\./)?((?:IGBlueprint|companion|IGWeld)/[A-Za-z0-9_/]+)\.lean\)"
for name, path in re.findall(link, readme):
    # the folder companion/ is a source root, so it is no part of the module name
    modules.add(re.sub(r'^companion/', '', path).replace('/', '.'))
    # a link whose text is the file's name names the file and no declaration
    if name != path.split('/')[-1]:
        # names of this library are written without their namespace IGBlueprint; other names are written in full
        in_library = path.startswith('IGBlueprint/') and not name.startswith('IGBlueprint.')
        full = 'IGBlueprint.' + name if in_library else name
        if full not in names:
            names.append(full)
if not names:
    sys.exit('the README and its detail files name no declaration')
with open('AxiomsOfReadme.lean', 'w', encoding='utf-8') as f:
    f.write(''.join(f'import {m}\n' for m in sorted(modules)) + ''.join(f'#print axioms {n}\n' for n in names))
run = subprocess.run(['lake', 'env', 'lean', 'AxiomsOfReadme.lean'], capture_output=True, text=True)
out = run.stdout + run.stderr
print(out)
seen, bad = set(), []
for m in re.finditer(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out, re.M):
    seen.add(m.group(1))
    extra = {a.strip() for a in (m.group(2) or '').split(',') if a.strip()} - STANDARD
    if extra:
        bad.append(f'{m.group(1)}: {", ".join(sorted(extra))}')
bad += [f'{n}: no answer' for n in names if n not in seen]
if run.returncode != 0 or bad:
    sys.exit('axiom check failed\n' + '\n'.join(bad))
print(f'{len(names)} declarations named in the README and its detail files use only {", ".join(sorted(STANDARD))}.')
