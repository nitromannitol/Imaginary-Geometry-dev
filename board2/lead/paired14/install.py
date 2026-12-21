"""Install the checked 14.2 sources and replace precisely its frozen proof hole."""
from pathlib import Path
import subprocess

board = Path(__file__).resolve().parent
tree = board.parents[2] / "lead/lean"
assert not subprocess.check_output(["git", "-C", str(tree), "status", "--porcelain"]).strip()
new = []
for source in sorted(board.glob("N14_2*.lean")):
    dest = tree / "IGBlueprint/Lib" / source.name
    if dest.exists():
        assert dest.read_bytes() == source.read_bytes(), dest
    else:
        new.append((source, dest))

frozen = tree / "IGBlueprint/S14.lean"
s = frozen.read_text()
start = s.index("theorem n14_2 ")
end = s.index("/-- 14.3.", start)
part = s[start:end]
assert part.count("  sorry\n") == 1
body = (board / "Body14").read_text()
trial = (board / "Trial14.lean").read_text()
assert body.strip() in trial
assert "import IGBlueprint.Lib.N14_2Adjacent\n" not in s

for source, dest in new:
    dest.write_bytes(source.read_bytes())
frozen.write_text("import IGBlueprint.Lib.N14_2Adjacent\n" +
                 s[:start] + part.replace("  sorry\n", body.rstrip() + "\n") + s[end:])
print("Installed", len(new), "new support modules and the checked 14.2 proof.")
