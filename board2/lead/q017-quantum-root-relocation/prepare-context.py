"""Capture exact Q017 source graphs and an isolated published build snapshot."""
from pathlib import Path
import hashlib
import re
import shutil
import subprocess
import sys

board = Path(__file__).resolve().parent
root = Path.cwd()
parent = 'ca585b100364ff75e214fcdc9ff195b9279cb4ea'
revision = '6a79ad853f186e4395db393db7d9424cbcd2cd68'
mode = sys.argv[1]
assert mode in ('frozen', 'published')
context = board / mode
assert not context.exists()
context.mkdir()

def git(*args):
    return subprocess.check_output(['git', *args])

def tree_sources(commit, working=False):
    sources = {}
    for line in git('ls-tree', '-r', '-z', commit, '--', 'IGBlueprint', 'IGBlueprint.lean').split(b'\0'):
        if not line:
            continue
        meta, filename = line.split(b'\t', 1)
        if not filename.endswith(b'.lean'):
            continue
        mode, kind, blob = meta.decode().split()
        assert mode == '100644' and kind == 'blob'
        path = Path(filename.decode())
        data = (root / path).read_bytes() if working else git('cat-file', 'blob', blob)
        assert hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest() == blob, path
        module = str(path.with_suffix('')).replace('/', '.')
        sources[module] = (path, data)
    return sources

def imports(data):
    return re.findall(r'^import (IGBlueprint(?:\.\S+)?)\s*$', data.decode(), re.M)

def ordered(sources):
    seen, active, order = set(), set(), []
    def visit(module):
        if module in seen:
            return
        assert module not in active, ('cycle', module)
        assert module in sources, ('missing', module)
        active.add(module)
        for dep in imports(sources[module][1]):
            visit(dep)
        active.remove(module)
        seen.add(module)
        order.append(module)
    visit('IGBlueprint')
    return order

if mode == 'frozen':
    old = tree_sources(parent)
    new = tree_sources(revision)
    commit = parent
else:
    commit = git('rev-parse', 'HEAD').decode().strip()
    assert not git('status', '--porcelain')
    assert commit == git('rev-parse', 'github/main').decode().strip()
    assert git('rev-parse', 'frozen-base').decode().strip() == parent
    old = tree_sources(commit, working=True)
    new = old.copy()
    for path in sorted((board / 'new').rglob('*.lean')):
        relative = path.relative_to(board / 'new')
        module = str(relative.with_suffix('')).replace('/', '.')
        previous = board / 'old' / relative
        if previous.exists():
            assert old[module][1] == previous.read_bytes(), relative
        else:
            assert module not in old
        new[module] = (relative, path.read_bytes())

old_order, new_order = ordered(old), ordered(new)
changed = {m for m in old.keys() | new.keys() if old.get(m) != new.get(m)}
assert changed == {'IGBlueprint', 'IGBlueprint.S76Quantum', 'IGBlueprint.S76QuantumArea', 'IGBlueprint.S76Welding'}
affected = changed.copy()
for m in new_order:
    if any(dep in affected for dep in imports(new[m][1])):
        affected.add(m)
assert 'IGBlueprint' in affected and 'IGBlueprint.S76Limit' in affected
old_run = old_order if mode == 'frozen' else [m for m in old_order if m in affected]
new_run = [m for m in new_order if m in affected]
if mode == 'frozen':
    assert len(old_order) == 281 + 1 and len(new_order) == 282 + 1, (len(old_order),len(new_order))
for side, sources, order, compile_order in [('old',old,old_order,old_run),('new',new,new_order,new_run)]:
    manifest = []
    for module in order:
        path, data = sources[module]
        manifest.append(f'{hashlib.sha256(data).hexdigest()}  {path}\n')
        local = context / side / path
        local.parent.mkdir(parents=True, exist_ok=True)
        local.write_bytes(data)
    (context / f'{side}-source.sha256').write_text(''.join(manifest))
    (context / f'{side}-order.txt').write_text(''.join(f'{sources[m][0]}\n' for m in compile_order))
    (context / f'{side}-closure.txt').write_text(''.join(f'{m}\n' for m in order))
if mode == 'published':
    base = root / '.lake/build/lib/lean'
    objects = context / 'olean'
    count = total = 0
    with (context / 'snapshot-artifacts.sha256').open('w') as out:
        for module in old_order:
            for ext in ('.olean', '.olean.private'):
                path = Path(module.replace('.', '/') + ext)
                src = base / path
                if not src.exists():
                    assert ext != '.olean', src
                    continue
                dst = objects / path
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, dst)
                digest = hashlib.sha256(src.read_bytes()).hexdigest()
                assert digest == hashlib.sha256(dst.read_bytes()).hexdigest(), path
                assert src.stat().st_ino != dst.stat().st_ino and dst.stat().st_nlink == 1
                out.write(f'{digest}  {path}\n')
                count += 1
                total += dst.stat().st_size
    print(f'{count} independent artifacts, {total} bytes, exact hashes checked.')
(context / 'source-revision.txt').write_text(commit + '\n')
print(mode, len(old_order), len(new_order), 'old compile', len(old_run), 'new affected compile', len(new_run))
print('Changed and transitive affected:', sorted(affected))
