#!/usr/bin/env bash
# Run only after the active Lean build is idle and the existing proof checkpoint
# is committed. The old-context verification was recorded at 08:01 EST.
set -euo pipefail
board=$(cd "$(dirname "$0")" && pwd)
old=d75b1a8d6ad662077bfb849542646fbc83fcce3a
new=472f0b54df88b525b9dabe0752b5a892b3efcfd8
[[ -z $(git status --porcelain) ]]
[[ $(git rev-parse frozen-base) == "$old" ]]
[[ $(git rev-parse frozen-base-lexical-20261220) == "$new" ]]
[[ $(git rev-parse "$new^") == "$old" ]]
[[ $(git rev-parse "$new^{tree}") == 0b5e73679c0a736de421aab204d5ac1f12eefba6 ]]
cmp "$board/baseline-types.jsonl" "$board/escaped-types.jsonl"
cmp "$board/baseline-import-context.txt" "$board/escaped-import-context.txt"
sha256sum "$board/baseline-types.jsonl" "$board/escaped-types.jsonl" "$board/baseline-import-context.txt" "$board/escaped-import-context.txt" > "$board/adoption-hashes.txt"
pre=$(git rev-parse HEAD)
git merge --no-ff "$new" -m 'Apply the approved frozen identifier escaping.'
post=$(git rev-parse HEAD)
git diff "$pre" "$post" -- > "$board/actual-merge.patch"
git diff "$old" "$new" -- > "$board/approved-baseline.patch"
cmp "$board/actual-merge.patch" "$board/approved-baseline.patch"
git tag -f frozen-base "$new"
printf 'pre_merge\t%s\nnew_baseline\t%s\nmerge\t%s\nactive_tag\t%s\n' "$pre" "$new" "$post" "$(git rev-parse frozen-base)" > "$board/adoption.tsv"
