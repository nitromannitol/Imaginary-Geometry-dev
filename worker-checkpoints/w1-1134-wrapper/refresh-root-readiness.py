"""Read-only source dependency review and imported probe preparation.
Run from the W1 Lean worktree after check-root-closure.py in both modes.
This script does not build, load Lean, or establish theorem correctness.
"""
from pathlib import Path
from functools import lru_cache
import hashlib
import re

board = Path(__file__).resolve().parent

def live(module):
    return Path(*module.split('.')).with_suffix('.lean')

for prefix in ('ROOT', 'TERMINAL'):
    modules = (board / f'{prefix}-CLOSURE.txt').read_text().splitlines()

    @lru_cache(None)
    def blockers(module):
        path = live(module)
        if not path.is_file():
            draft = board / path.name
            if module.startswith('IGBlueprint.Lib.N25_6') and draft.is_file():
                path = draft
            else:
                return frozenset([module])
        dependencies = []
        for line in path.read_text().splitlines():
            if line.startswith('import '):
                dependencies.extend(name for name in line.split()[1:] if name.startswith('IGBlueprint.'))
        return frozenset().union(*(blockers(dep) for dep in dependencies))

    pending = [m for m in modules if m.startswith('IGBlueprint.Lib.N25_6') and not live(m).exists()]
    ready = [m for m in pending if not blockers(m)]
    held = [m for m in pending if blockers(m)]
    (board / f'{prefix}-READY-AFTER-0852.txt').write_text('\n'.join(ready) + '\n')
    (board / f'{prefix}-PENDING-EXTERNAL.tsv').write_text(
        'module\tmissing dependency paths\n' +
        '\n'.join(m + '\t' + ','.join(sorted(blockers(m))) for m in held) + '\n')
    print(prefix, len(pending), len(ready), len(held))

output = board / 'all-root-probes'
output.mkdir(exist_ok=True)
index = ['module\tpublic probes\tsource sha256']
total = 0
for module in (board / 'ROOT-CLOSURE.txt').read_text().splitlines():
    if not module.startswith('IGBlueprint.Lib.N25_6') or live(module).exists():
        continue
    source = board / live(module).name
    declarations = []
    namespaces = []
    for line in source.read_text().splitlines():
        namespace = re.match(r'^namespace\s+([\w.]+)\s*$', line)
        if namespace:
            namespaces.append(namespace.group(1))
        end = re.match(r'^end\s+([\w.]+)\s*$', line)
        if end and namespaces and end.group(1) == namespaces[-1]:
            namespaces.pop()
        declaration = re.match(
            r"^(?:noncomputable\s+|protected\s+)?(?:theorem|lemma|def|abbrev|structure|instance)\s+([\w.']+)", line)
        if declaration:
            declarations.append('.'.join(namespaces + [declaration.group(1)]))
    assert declarations, module
    (output / ('Audit' + source.name)).write_text(
        f'import {module}\n\n' + ''.join('#print axioms ' + name + '\n' for name in declarations))
    total += len(declarations)
    index.append(f'{module}\t{len(declarations)}\t{hashlib.sha256(source.read_bytes()).hexdigest()}')
(output / 'index.tsv').write_text('\n'.join(index) + '\n')
print(len(index) - 1, 'modules,', total, 'public declaration probes')
