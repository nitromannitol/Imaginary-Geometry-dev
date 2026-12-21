#!/usr/bin/env python3
"""Read-only byte-for-byte verification of a pushed board snapshot."""
import csv
import hashlib
import io
import subprocess
import sys

revision = sys.argv[1]
commit = subprocess.check_output(['git', 'rev-parse', revision], text=True).strip()
manifest = subprocess.check_output(['git', 'show', f'{commit}:SNAPSHOT-MANIFEST.tsv'])
rows = list(csv.DictReader(io.StringIO(manifest.decode()), delimiter='\t'))
files = {}
for line in subprocess.check_output(['git', 'ls-tree', '-rz', commit]).split(b'\0'):
    if not line:
        continue
    info, path = line.split(b'\t', 1)
    mode, kind, oid = info.split()
    if kind == b'blob':
        files[path.decode()] = oid
assert len(rows) == len({row['path'] for row in rows})
assert set(files).difference({'README.md', 'SNAPSHOT-MANIFEST.tsv'}) == {row['path'] for row in rows}
proc = subprocess.Popen(['git', 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
size_total = 0
for row in rows:
    oid = files[row['path']]
    proc.stdin.write(oid + b'\n')
    proc.stdin.flush()
    actual_oid, kind, size = proc.stdout.readline().split()
    assert actual_oid == oid and kind == b'blob'
    size = int(size)
    assert size == int(row['bytes']), row['path']
    digest = hashlib.sha256()
    remaining = size
    while remaining:
        chunk = proc.stdout.read(min(remaining, 1024 * 1024))
        assert chunk, row['path']
        digest.update(chunk)
        remaining -= len(chunk)
    assert proc.stdout.read(1) == b'\n'
    assert digest.hexdigest() == row['sha256'], row['path']
    size_total += size
proc.stdin.close()
assert proc.wait() == 0
print(f'PASS {commit}: {len(rows)} files, {size_total} bytes, exact tree membership and SHA256, zero mismatches')
