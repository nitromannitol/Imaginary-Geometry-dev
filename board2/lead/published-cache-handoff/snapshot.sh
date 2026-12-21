#!/usr/bin/env bash
# Invoked by lead after exact full build, affected targets and probes
# pass, with no active writer in lead's live cache. The independent
# audit and GitHub publication must pass before releasing READY.
set -euo pipefail
folder=$(cd "$(dirname "$0")" && pwd)
head=$1
[[ $(git rev-parse HEAD) = "$head" && -z $(git status --porcelain) ]]
evidence="$folder/../$head"
rg -q "Build completed successfully" "$evidence/full-build.log"
rg -q "Build completed successfully" "$evidence/targets.log"
rg -q "LAKE OK" "$evidence/build.log"
src="$PWD/.lake/build"
out="$folder/$head"
[[ ! -e "$out/READY" ]]
mkdir -p "$out/build/lib" "$out/build/ir"
avail=$(df -B1 --output=avail "$PWD" | tail -1 | tr -d ' ')
[[ "$avail" -gt $((72*1024*1024*1024)) ]]
printf '%s\n' "$head" > "$out/HEAD"
nice -n 10 ionice -c3 rsync -rt --stats "$src/lib/" "$out/build/lib/" > "$out/lib.log" 2>&1
nice -n 10 ionice -c3 rsync -rt --stats --include='*/' --include='*.c' --include='*.c.hash' --exclude='*' "$src/ir/" "$out/build/ir/" > "$out/ir.log" 2>&1
python3 "$folder/verify.py" "$src" "$out/build" | tee "$out/verify.log"
[[ $(git rev-parse HEAD) = "$head" && -z $(git status --porcelain) ]]
# The lead creates READY only after confirming this revision is published.
