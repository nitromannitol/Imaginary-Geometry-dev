#!/usr/bin/env bash
# Run only following written Q004 authorization, independent Q002 review,
# exact old-context and current-context elaboration, and an idle lead build.
set -euo pipefail
b=$(cd "$(dirname "$0")" && pwd)
tree=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/lead/lean
reg=/mnt/bigfiles/lean-coord-suna/codex-takeover/verification-20261217/ig/audit-base.txt
old=472f0b54df88b525b9dabe0752b5a892b3efcfd8
newtree=1ee4723097cb204711ba657cf273512534446d3b
cd "$tree"
[[ -s "$b/approved-amendment-answer.md" ]]
[[ -z $(git status --porcelain) && $(git rev-parse frozen-base) == "$old" ]]
[[ $(sha256sum "$b/amended-q002.patch" | cut -d' ' -f1) == da5edddf944de1355f7000600337921792dd27b61a0f60b45c976f7ab12e750a ]]
[[ $(cat "$b/amended-tree.txt") == "$newtree" ]]
[[ $(git write-tree) == $(git rev-parse HEAD^{tree}) ]]
cmp "$reg" "$b/audit-base-before.txt"
[[ $(sha256sum "$b/audit-base-approved-candidate.txt" | cut -d' ' -f1) == 82d1f04a88fd8570c2dee3ef7565b3934f41a3d986606b2a6df68d5fc1a33888 ]]
# The exact amended tree has the original approved parent, and nothing else.
new=$(git commit-tree "$newtree" -p "$old" -m 'Repair the frozen local quantum measures and bead-welding statements.')
[[ $(git rev-parse "$new^{tree}") == "$newtree" && $(git rev-parse "$new^") == "$old" ]]
pre=$(git rev-parse HEAD)
git diff --binary --full-index "$old" "$new" > "$b/revised-baseline.patch"
cmp "$b/revised-baseline.patch" "$b/amended-q002.patch"
# Confirm the proof-only integration has not changed the affected source files.
for m in S76Quantum S76Welding S76Limit; do
  [[ $(git rev-parse "$pre:IGBlueprint/$m.lean") == $(git rev-parse "28ec5702:IGBlueprint/$m.lean") ]]
done
git merge --no-ff "$new" -m 'Adopt the approved Section 76 statement corrections.'
post=$(git rev-parse HEAD)
git diff --binary --full-index "$pre" "$post" > "$b/actual-merge.patch"
# Full-index context for S76Limit includes the already verified extra import/proof;
# compare resulting live source bytes rather than patch context differences.
for m in S76Quantum S76Welding S76Limit; do cmp "IGBlueprint/$m.lean" "$b/current/IGBlueprint/$m.lean"; done
H=/mnt/bigfiles/lean-coord-suna/teams/IG/tools
python3 "$H/check-frozen.py" "$tree" "$new" > "$b/prospective-frozen.log"
python3 "$H/leakcheck.py" "$tree" > "$b/prospective-leak.log"
python3 "$H/dupcheck.py" "$tree" > "$b/prospective-dup.log"
# Explicit approvals cover this exact revised base. Archive the old tag, new tag and data.
git tag frozen-base-pre-section76-20261220 "$old"
git tag frozen-base-section76-20261220 "$new"
git tag -f frozen-base "$new"
cp "$b/audit-base-approved-candidate.txt" "$reg"
cmp "$b/audit-base-approved-candidate.txt" "$reg"
[[ $(git rev-parse lake-base) == 6be5701d6ef9bdf3e3d5e8780cd13ffe8a71b2de ]]
printf 'prior_frozen_commit\t%s\nnew_frozen_commit\t%s\nnew_frozen_tree\t%s\npre_merge\t%s\nmerged\t%s\n' "$old" "$new" "$newtree" "$pre" "$post" > "$b/adoption.tsv"
sha256sum "$b/adoption.tsv" "$b/revised-baseline.patch" "$b/actual-merge.patch" "$reg" > "$b/adoption-hashes.txt"
cat "$b/adoption.tsv"
