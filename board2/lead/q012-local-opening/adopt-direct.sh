#!/usr/bin/env bash
# Exact direct Q012/Q015 revision, after the previous candidate is published.
set -euo pipefail
b=$(cd "$(dirname "$0")" && pwd)
tree=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/lead/lean
reg=/mnt/bigfiles/lean-coord-suna/codex-takeover/verification-20261217/ig/audit-base.txt
h=/mnt/bigfiles/lean-coord-suna/teams/IG/tools
old=1f79c7a09ea5d82f68fe9396865114e9536e41f6
new=ca585b100364ff75e214fcdc9ff195b9279cb4ea
newtree=e714b387aec42ed7686a028560c4261e25f6c4ba
cd "$tree"
[[ -z $(git status --porcelain) && $(git rev-parse frozen-base) == "$old" ]]
pre=$(git rev-parse HEAD)
[[ "$pre" == "$(git rev-parse github/main)" ]]
[[ "$pre" == "$(git ls-remote github refs/heads/main | cut -f1)" ]]
git merge-base --is-ancestor 63ae525f2ea54dd59f12cefb9cffdad2068d7c4d "$pre"
[[ -f "../.."/board2/lead/"$pre"/audit.log ]]
[[ -s "$b/independent-c1-actual-review.md" ]]
[[ $(sha256sum "$b/independent-c1-actual-review.md" | cut -d' ' -f1) == bc77218585745916a14ced13662da8fb6b78f320cc6dd2836d2b653940d5492e ]]
[[ $(git rev-parse "$new^") == "$old" && $(git rev-parse "$new^{tree}") == "$newtree" ]]
git diff --binary "$old" "$new" > "$b/adopted-baseline.patch"
cmp "$b/adopted-baseline.patch" "$b/prospective-diff.patch"
[[ $(sha256sum "$b/adopted-baseline.patch" | cut -d' ' -f1) == e7e1fa213b6bc1ea60e8232632036c16359f7b1b4a3f5053e23729352d791b9f ]]
cmp "$reg" "$b/audit-base-before.txt"
[[ $(sha256sum "$b/audit-base-candidate.txt" | cut -d' ' -f1) == 802057a454573a2f0213332c12db6481ee5872797465222714bbe5a6179a015e ]]
cmp IGBlueprint/S25Interior.lean "$b/old/IGBlueprint/S25Interior.lean"
git merge --no-ff "$new" -m 'Adopt the approved local opening definition.'
post=$(git rev-parse HEAD)
[[ $(git diff --name-only "$pre" "$post") == IGBlueprint/S25Interior.lean ]]
cmp IGBlueprint/S25Interior.lean "$b/new/IGBlueprint/S25Interior.lean"
git diff --binary "$pre" "$post" > "$b/actual-merge.patch"
cmp "$b/actual-merge.patch" "$b/prospective-diff.patch"
python3 "$h/check-frozen.py" "$tree" "$new" > "$b/prospective-frozen.log"
python3 "$h/leakcheck.py" "$tree" > "$b/prospective-leak.log"
python3 "$h/dupcheck.py" "$tree" > "$b/prospective-dup.log"
git tag frozen-base-pre-local-opening-20261221 "$old"
git tag frozen-base-local-opening-20261221 "$new"
git tag -f frozen-base "$new"
cp "$b/audit-base-candidate.txt" "$reg"
cmp "$reg" "$b/audit-base-candidate.txt"
printf 'prior_frozen_commit\t%s\nnew_frozen_commit\t%s\nnew_frozen_tree\t%s\npre_merge\t%s\nmerged\t%s\n' "$old" "$new" "$newtree" "$pre" "$post" > "$b/adoption.tsv"
sha256sum "$b/adoption.tsv" "$b/adopted-baseline.patch" "$b/actual-merge.patch" "$reg" > "$b/adoption-hashes.txt"
cat "$b/adoption.tsv"
