#!/bin/bash
# Apply the explicitly reviewed recovery commits after baseline verification.
set -euo pipefail
board=$(cd "$(dirname "$0")" && pwd)
tree=$(realpath "$board/../../../lead/lean")
cd "$tree"
[[ -z $(git status --porcelain) ]]
base=$(git rev-parse HEAD)
[[ "$base" = 101bc5c132d54e2517725554b862878528562032 ]]
[[ $(cat "$board/../ledger.sha") = "$base" ]]
git fetch github
git merge-base --is-ancestor github/main HEAD
while IFS=$'\t' read -r role sha subject; do
    [[ $role = role ]] && continue
    git cherry-pick "$sha"
    printf '%s\t%s\t%s\n' "$role" "$sha" "$(git rev-parse HEAD)" >> "$board/integrated.tsv"
done < "$board/ready-commits.tsv"
for f in "$board"/reviewed-sources/*.lean; do
    cmp "$f" "IGBlueprint/Lib/$(basename "$f")"
done
git diff --check "$base"
git diff --stat "$base"
