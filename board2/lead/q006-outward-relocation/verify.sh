#!/usr/bin/env bash
# Run only through admitted LQ. All changed artifacts are private.
set -euo pipefail
b=$(cd "$(dirname "$0")" && pwd)
stable="$b/../next-direct-modules/olean"
lean_exe=$(elan which lean)
base=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$b/olean:$stable:$base"
"$lean_exe" "$b/DeclarationDump.lean" > "$b/declarations-old.log" 2>&1
"$lean_exe" --root="$b/sources" -o "$b/olean/IGBlueprint/OutwardAssertions.olean" "$b/sources/IGBlueprint/OutwardAssertions.lean" > "$b/new-assertions.log" 2>&1
mkdir -p "$b/original-root-objects"
find "$b/olean/IGBlueprint" -maxdepth 1 -type f \( -name 'S42Continuation.olean*' -o -name 'S42Continuation.ilean*' \) -exec mv -t "$b/original-root-objects" -- {} +
"$lean_exe" --root="$b/sources" -o "$b/olean/IGBlueprint/S42Continuation.olean" "$b/sources/IGBlueprint/S42Continuation.lean" > "$b/new-root.log" 2>&1
"$lean_exe" "$b/DeclarationDump.lean" > "$b/declarations-new.log" 2>&1
cmp "$b/declarations-old.log" "$b/declarations-new.log"
rg '^C ' "$b/declarations-old.log" > "$b/old-rows.txt"
rg '^C ' "$b/declarations-new.log" > "$b/new-rows.txt"
python3 - "$b" <<'PY'
from pathlib import Path
import sys, hashlib
b=Path(sys.argv[1])
old=(b/'old-rows.txt').read_text().splitlines()
base=set(Path('/mnt/bigfiles/lean-coord-suna/codex-takeover/verification-20261217/ig/audit-base.txt').read_text().splitlines())
expected="""C IGBlueprint.Outward.avoidsVertices def 2160426760 33377473
C IGBlueprint.Outward.cutLaw def 1150699433 1955318396
C IGBlueprint.Outward.cutLaw._proof_1 thm 1237143868 -
C IGBlueprint.Outward.heights def 1924213554 22518279
C IGBlueprint.Outward.recordsOnly def 487526410 355657558
C IGBlueprint.Outward.works def 648318256 1666152149
C IGBlueprint.n42_1 thm 1722951730 -
"""
assert old==expected.splitlines()
assert len(old)==len(set(old))==7
assert hashlib.sha256((b/'old-rows.txt').read_bytes()).hexdigest()=='068cb30c3949a4cfd109d84014656bd07d00d01e9332fee5aa9c2c0fe689e951'
assert (b/'old-rows.txt').read_bytes()==(b/'new-rows.txt').read_bytes()
assert all(r in base for r in old),[r for r in old if r not in base]
assert all(' AXIOM ' not in r for r in old)
print(len(old),'exact original baseline constant rows; full elaborated type/definition-expression reprs identical.')
PY
sha256sum "$b/declarations-old.log" "$b/declarations-new.log" "$b/old-rows.txt" "$b/new-rows.txt"
