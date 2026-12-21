#!/usr/bin/env bash
set -euo pipefail
b=$(cd "$(dirname "$0")" && pwd)
lean_exe=$(elan which lean)
base=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$b/olean:$base"
"$lean_exe" "$b/DeclarationDump.lean" > "$b/declarations-old.log" 2>&1
mkdir -p "$b/original-root-objects"
for m in S22 Gauges; do
  find "$b/olean/IGBlueprint" -maxdepth 1 -type f \( -name "$m.olean*" -o -name "$m.ilean*" \) -exec mv -t "$b/original-root-objects" -- {} +
done
for m in S22Data S22 Gauges; do
  "$lean_exe" --root="$b/sources" -o "$b/olean/IGBlueprint/$m.olean" "$b/sources/IGBlueprint/$m.lean" > "$b/new-$m.log" 2>&1
done
"$lean_exe" "$b/DeclarationDump.lean" > "$b/declarations-new.log" 2>&1
rg -v '^OWNER ' "$b/declarations-old.log" > "$b/expressions-old.log"
rg -v '^OWNER ' "$b/declarations-new.log" > "$b/expressions-new.log"
cmp "$b/expressions-old.log" "$b/expressions-new.log"
rg '^C ' "$b/declarations-old.log" > "$b/old-rows.txt"
rg '^C ' "$b/declarations-new.log" > "$b/new-rows.txt"
python3 - "$b" <<'PY'
from pathlib import Path
import sys,hashlib
b=Path(sys.argv[1]);old=(b/'old-rows.txt').read_text().splitlines()
base=set(Path('/mnt/bigfiles/lean-coord-suna/codex-takeover/verification-20261217/ig/audit-base.txt').read_text().splitlines())
assert old and len(old)==len(set(old))
assert all(r in base for r in old),[r for r in old if r not in base]
assert all(' AXIOM ' not in r for r in old)
assert (b/'old-rows.txt').read_bytes()==(b/'new-rows.txt').read_bytes()
expected={
 ('old','IGBlueprint.S22'):(17,'975a6d9030b63bf0cca796c18f3b0f320397048c41e4be64a28204b114d8685b'),
 ('new','IGBlueprint.S22Data'):(16,'0dece45446c791055e7f88363e763d3266cea59c2947a186e9b8d175136ae2fe'),
 ('new','IGBlueprint.S22'):(1,'d44382edbfad70cb41c27dac478c1e741b82bf3af7df65461cf7d94fecc3995d'),
 **{(side,'IGBlueprint.Gauges'):(65,'d96e6971d252b7d3ddf270e7ce6c703fd948a8a13c9b1e28aaa5e739c390b222') for side in ['old','new']}}
for side in ['old','new']:
    rows=(b/(side+'-rows.txt')).read_text().splitlines()
    assert len(rows)==len(set(rows))==82
    assert hashlib.sha256(('\n'.join(sorted(rows))+'\n').encode()).hexdigest()=='ead79a18cbb18d40ba2ec38a789ddad8906ec5ad9b554f81763f67f6520b7a7d'
    groups={}
    for row in (b/('declarations-'+side+'.log')).read_text().splitlines():
        if row.startswith('OWNER '):
            _,mod,c=row.split(' ',2);groups.setdefault(mod,[]).append(c)
    assert set(groups)=={m for s,m in expected if s==side}
    for m,lines in groups.items():
        assert len(lines)==len(set(lines))
        digest=hashlib.sha256(('\n'.join(sorted(lines))+'\n').encode()).hexdigest()
        assert (len(lines),digest)==expected[side,m],(side,m,len(lines),digest)
        print(side,m,len(lines),digest)
    assert sorted(c for lines in groups.values() for c in lines)==sorted(rows)
print(len(old),'exact original frozen constant rows, identical complete elaborated type and definition expression reprs.')
PY
sha256sum "$b/expressions-old.log" "$b/expressions-new.log" "$b/old-rows.txt" "$b/new-rows.txt"
