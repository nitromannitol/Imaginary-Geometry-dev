#!/usr/bin/env bash
set -euo pipefail
b=$(cd "$(dirname "$0")" && pwd)
expected=63ae525f2ea54dd59f12cefb9cffdad2068d7c4d
out="$b/actual-63ae525f"
while ! rg -q 'LAKE OK' "$b/queue.log"; do
  if rg -q 'LAKE FAILED|Terminated' "$b/queue.log"; then echo 'Full verification failed; independent audit not submitted.'; exit 1; fi
  [[ $(git rev-parse HEAD) = "$expected" && -z $(git status --porcelain) ]]
  sleep 20
done
[[ $(git rev-parse HEAD) = "$expected" && -z $(git status --porcelain) ]]
rg -q 'Build completed successfully' "$out/full-build.log"
rg -q 'Build completed successfully' "$out/targets.log"
python3 "$b/check-actual-probes.py" "$out" > "$out/independent-probe-recheck.log"
LQ_LOCAL=1 /mnt/bigfiles/lean-coord-suna/codex-takeover/verification-20261217/ig/audit.sh "$PWD" 2>&1 | tee "$b/audit-queue.log"
