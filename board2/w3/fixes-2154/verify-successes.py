#!/usr/bin/env python3
"""Generate imported axiom probes for explicitly successful module builds."""
import argparse
import hashlib
import json
import re
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("--log", type=Path, action="append", default=[])
p.add_argument("--module-list", type=Path, action="append", default=[])
p.add_argument("--sources", type=Path, required=True)
p.add_argument("--output", type=Path, required=True)
args = p.parse_args()
source_snapshot = json.loads(args.sources.read_text())
built = set()
for listing in args.module_list:
    built.update(listing.read_text().splitlines())
for log in args.log:
    for line in log.read_text(errors="replace").splitlines():
        m = re.search(r"\bBuilt (IGBlueprint\.Lib\.N(?:3_2|24_3)[\w]+)\s*\(", line)
        if m:
            built.add(m.group(1))
args.output.mkdir(parents=True, exist_ok=True)
manifest = {}
for lane in ["3_2", "24_3"]:
    modules = []
    names = []
    for module in sorted(built):
        if not module.startswith(f"IGBlueprint.Lib.N{lane}"):
            continue
        path = Path(module.replace(".", "/") + ".lean")
        if str(path) not in source_snapshot:
            continue
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        if digest != source_snapshot[str(path)]:
            raise SystemExit(f"Source changed during batch: {path}")
        data = path.read_text()
        declarations = re.findall(r"^(?:@\[[^\n]*\]\s*)?(?:noncomputable\s+)?(?:theorem|def|abbrev|structure)\s+([A-Za-z_][\w.']*)", data, flags=re.M)
        if not declarations:
            raise SystemExit(f"No public declarations recognized in {path}")
        modules.append(module)
        names.extend(f"IGBlueprint.Lib.N{lane}.{name}" for name in declarations)
        manifest[module] = {"sha256": digest, "declarations": declarations}
    if modules:
        (args.output / f"probe-{lane}.lean").write_text(
            "\n".join([f"import {module}" for module in modules] + [""] +
                      [f"#print axioms {name}" for name in names]) + "\n"
        )
        (args.output / f"names-{lane}.txt").write_text("\n".join(names) + "\n")
(args.output / "built.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(f"Probes generated for {len(manifest)} successful module(s)")
