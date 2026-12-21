#!/usr/bin/env python3
"""Require one printed, standard-only axiom result per requested declaration."""
import re
import sys
from pathlib import Path

names = set(Path(sys.argv[1]).read_text().splitlines())
records = {}
for m in re.finditer(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", Path(sys.argv[2]).read_text(errors="replace"), flags=re.M):
    records[m.group(1)] = {x.strip() for x in (m.group(2) or "").split(",") if x.strip()}
allowed = {"propext", "Classical.choice", "Quot.sound"}
missing = names - records.keys()
bad = {name: records[name] - allowed for name in names & records.keys() if records[name] - allowed}
if missing or bad:
    print(f"FAIL missing={sorted(missing)} nonstandard={bad}")
    raise SystemExit(1)
print(f"PASS {len(names)} exact imported declarations, standard axioms only")
