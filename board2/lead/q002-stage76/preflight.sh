#!/usr/bin/env bash
# Verify an exact approved Section 76 patch in an independent scratch overlay.
set -euo pipefail
board=$(cd "$(dirname "$0")" && pwd)
tree=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/lead/lean
cd "$tree"
base_lean_path=$(lake env printenv LEAN_PATH)
lean_exe=$(elan which lean)
[[ -z $(git status --porcelain) ]]
[[ -s "$board/approved.patch" ]]
[[ -s "$board/approved-answer.md" ]]
mkdir -p "$board/current/IGBlueprint" "$board/current/olean/IGBlueprint"
for n in S76Quantum S76Welding S76Limit; do
  cp "$tree/IGBlueprint/$n.lean" "$board/current/IGBlueprint/$n.lean"
done
cd "$board/current"
git apply --no-index --check "$board/approved.patch"
git apply --no-index "$board/approved.patch"
sha256sum IGBlueprint/S76*.lean > "$board/current-source-hashes.tsv"
export LEAN_PATH="$board/current/olean:$tree/.lake/build/lib/lean:$base_lean_path"
printf '%s\n' "$LEAN_PATH" > "$board/current-import-path.txt"
# Lean resolves the package root in the first path containing IGBlueprint.
# Copy the unchanged imported module artifacts privately to the scratch root.
rsync -rt --exclude='S76Quantum.*' --exclude='S76Welding.*' --exclude='S76Limit.*' "$tree/.lake/build/lib/lean/IGBlueprint/" "$board/current/olean/IGBlueprint/"
for n in S76Quantum S76Welding S76Limit; do
  if ! "$lean_exe" -o "olean/IGBlueprint/$n.olean" "IGBlueprint/$n.lean" > "$board/current-$n.log" 2>&1; then
    cat "$board/current-$n.log"
    exit 1
  fi
  cat "$board/current-$n.log"
done
