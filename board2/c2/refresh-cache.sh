#!/usr/bin/env bash
# Private cache refresh for the igc-c2 slot (approved by lead, relayed to c2 ~14:47 UTC; lead STATUS 09:46 EST).
# Copies the finished lead build outputs into claude2/lean/.lake/build as independent files:
#   lib: every file (olean, ilean, olean.hash, ilean.hash, trace, ...)
#   ir : only *.c and *.c.hash (setup.json is rewritten before each compile and never read later)
# No source, board or draft files are touched. Lake revalidates every trace against
# this tree's sources at the next LQ build.
set -euo pipefail
RUN=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217
SRC=$RUN/lead/lean/.lake/build
DST=$RUN/claude2/lean/.lake/build
B=$RUN/board2/c2/refresh
mkdir -p "$B"
stamp() { date -u '+%Y-%m-%d %H:%M:%S UTC'; }
echo "start $(stamp)" | tee "$B/refresh.log"

# Preconditions: no lake writing in either tree.
# Any lake/lean process whose cwd is the tree. For the lead tree, read-only
# `lake env lean FILE` / `lean FILE` commands without -o are allowed (lead 28ec5702
# STABLE CACHE READY message); any other lake command or any `-o` writer aborts.
busy() { for p in $(pgrep -x lake || true; pgrep -x lean || true); do
    [ "$(readlink /proc/$p/cwd 2>/dev/null)" = "$1" ] || continue
    cmd=$(tr '\0' ' ' < /proc/$p/cmdline)
    if [ "$2" = allow-readonly ] && ! grep -qw -- '-o' <<<"$cmd" && \
       { grep -Eq '(^|/)lake env lean ' <<<"$cmd" || grep -Eq '^lean [^ ]+\.lean *$' <<<"$cmd"; }; then
      echo "allowed read-only lead process $p: $cmd" >&2; continue
    fi
    echo $p; done; }
lb=$(busy $RUN/lead/lean allow-readonly 2>>"$B/refresh.log"); mb=$(busy $RUN/claude2/lean strict)
[ -z "$lb" ] || { echo "ABORT: lead lake busy: $lb" | tee -a "$B/refresh.log"; exit 3; }
[ -z "$mb" ] || { echo "ABORT: own lake busy: $mb" | tee -a "$B/refresh.log"; exit 3; }
LH=$(git -C $RUN/lead/lean rev-parse HEAD); echo "lead HEAD $LH" | tee -a "$B/refresh.log"
[ "$LH" = 28ec5702d82af483210b395c230b9d983ccb1802 ] || { echo "ABORT: lead HEAD is not the announced stable tip" | tee -a "$B/refresh.log"; exit 4; }
echo "own  HEAD $(git -C $RUN/claude2/lean rev-parse HEAD)" | tee -a "$B/refresh.log"
git -C $RUN/claude2/lean status --porcelain > "$B/own-status-before.txt"
git -C $RUN/claude2/lean diff --stat $(git -C $RUN/lead/lean rev-parse HEAD) -- . > "$B/own-vs-lead-diffstat.txt" || true

# Copy (rsync writes temp files then renames: fresh inodes, never hard links).
rsync -rt --stats "$SRC/lib/" "$DST/lib/" > "$B/rsync-lib.log" 2>&1
rsync -rt --stats --include='*/' --include='*.c' --include='*.c.hash' --exclude='*' \
  "$SRC/ir/" "$DST/ir/" > "$B/rsync-ir.log" 2>&1
echo "copied $(stamp)" | tee -a "$B/refresh.log"

# Evidence: counts, hard links, inode overlap, sampled content equality.
{
  echo "lib files lead $(find $SRC/lib -type f | wc -l) own $(find $DST/lib -type f | wc -l)"
  echo "ir c files lead $(find $SRC/ir -type f \( -name '*.c' -o -name '*.c.hash' \) | wc -l) own $(find $DST/ir -type f \( -name '*.c' -o -name '*.c.hash' \) | wc -l)"
  echo "own files with link count > 1: $(find $DST/lib $DST/ir -type f -links +1 | wc -l)"
} | tee -a "$B/refresh.log"
python3 - "$SRC" "$DST" <<'EOF' | tee -a "$B/refresh.log"
import os, sys, hashlib, random
src, dst = sys.argv[1], sys.argv[2]
rel = []
for root in ('lib', 'ir'):
    for d, _, fs in os.walk(os.path.join(src, root)):
        for f in fs:
            if root == 'ir' and not (f.endswith('.c') or f.endswith('.c.hash')):
                continue
            rel.append(os.path.relpath(os.path.join(d, f), src))
shared = missing = 0
for r in rel:
    a, b = os.path.join(src, r), os.path.join(dst, r)
    if not os.path.exists(b):
        missing += 1; continue
    sa, sb = os.stat(a), os.stat(b)
    if (sa.st_dev, sa.st_ino) == (sb.st_dev, sb.st_ino):
        shared += 1
print(f'checked {len(rel)} lead outputs: missing in own {missing}, shared inodes {shared}')
random.seed(20261220)
sample = random.sample(rel, min(2000, len(rel)))
bad = 0
for r in sample:
    h = [hashlib.sha256(open(os.path.join(x, r), 'rb').read()).hexdigest() for x in (src, dst)]
    bad += h[0] != h[1]
print(f'sha256 sample {len(sample)} files: {bad} mismatches')
EOF
echo "done $(stamp)" | tee -a "$B/refresh.log"
