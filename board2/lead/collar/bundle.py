from pathlib import Path
import re, runpy, hashlib

d = Path(__file__).resolve().parent
files = {"IGBlueprint.Lib." + f.stem: f for f in d.glob("N4_1Slab*.lean")}
names = runpy.run_path("/mnt/bigfiles/lean-coord-suna/teams/IG/tools/dupcheck.py")["names"]
deps = {k: re.findall(r"^import (\S+)", f.read_text(), re.M) for k, f in files.items()}
seen = set()
order = []
def visit(k):
    if k in seen:
        return
    for i in deps[k]:
        if i in files:
            visit(i)
    seen.add(k)
    order.append(k)
for k in sorted(files):
    visit(k)
imports = sorted({i for k in order for i in deps[k] if i not in files})
blocks = ["\n".join("import " + i for i in imports) + "\n"]
manifest = []
for k in order:
    f = files[k]
    s = "\n".join(l for l in f.read_text().splitlines() if not l.startswith("import ")).strip()
    block = "section\n" + s + "\nend\nend\n"
    manifest.append((k, sum(x.count("\n") for x in blocks) + 1,
                     block.count("\n"), hashlib.sha256(f.read_bytes()).hexdigest()))
    blocks.append(block)
checks = [n for k in order for n, l, priv in names(files[k]) if not priv]
blocks.append("\n".join("#print axioms " + n for n in checks) + "\n")
(d / "TrialSlabFull.lean").write_text("".join(blocks))
(d / "TrialSlabFull.tsv").write_text("\n".join("\t".join(map(str,m)) for m in manifest) + "\n")
print(len(order), "modules", len(checks), "declarations")
