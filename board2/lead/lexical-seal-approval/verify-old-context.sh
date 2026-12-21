#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/old-context"
old=/mnt/bigfiles/lean-coord-suna/teams/IG/dms-ig-sol/blueprint/results/ig-test
mkdir -p .lake/build/lib/lean/IGBlueprint
export LEAN_PATH="$(pwd)/.lake/build/lib/lean:$old/.lake/build/lib/lean"
for pkg in "$old"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$pkg"
done
export LEAN_PATH
lean --version
# Re-elaborate the exact current frozen baseline in its unchanged old external import context.
while IFS= read -r source; do
  dest=".lake/build/lib/lean/${source%.lean}.olean"
  mkdir -p "$(dirname "$dest")"
  lean -o "$dest" "$source" > "../baseline-${source##*/}.log" 2>&1
done < ../baseline-closure-order.txt
lean ../Types.lean > ../baseline-types.log 2>&1
mv ../types-current.jsonl ../baseline-types.jsonl
mv ../import-context-current.txt ../baseline-import-context.txt
# Apply the reviewed lexical-only patch to this scratch baseline, never to the live tree.
git apply ../../thirteenth-integration/proposed-ahmed-lexical-only.patch
while IFS= read -r source; do
  dest=".lake/build/lib/lean/${source%.lean}.olean"
  lean -o "$dest" "$source" > "../escaped-${source##*/}.log" 2>&1
done < ../escaped-rebuild-order.txt
lean ../Types.lean > ../escaped-types.log 2>&1
mv ../types-current.jsonl ../escaped-types.jsonl
mv ../import-context-current.txt ../escaped-import-context.txt
cmp ../baseline-import-context.txt ../escaped-import-context.txt
cmp ../baseline-types.jsonl ../escaped-types.jsonl
sha256sum ../baseline-types.jsonl ../escaped-types.jsonl ../baseline-import-context.txt ../escaped-import-context.txt
wc -l ../baseline-types.jsonl
