#!/bin/bash
# igc-c2: one combined queue submission (run only via lq --cmd): lake build of the given modules,
# then imported axiom probes, each with its own result marker.
# usage: batch.sh "<Module ...>" probe1.lean probe2.lean ...
T=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/claude2/lean
cd $T || exit 9
echo "=== build start $(date -u +%H:%M:%S) HEAD $(git rev-parse HEAD)"
lake build $1 > /tmp/c2-batch-build.out 2>&1; brc=$?
awk '/^[✔⚠✖ℹ] \[/{keep=($0 ~ /N6_4/ || $0 ~ /^✖/)} keep || /^(Build completed|error: build failed|Some required|- )/' /tmp/c2-batch-build.out | head -c 80000
echo "=== build rc $brc $(date -u +%H:%M:%S)"
shift
for f in "$@"; do
  echo "=== probe $f $(date -u +%H:%M:%S)"
  lake env lean "$f" > /tmp/c2-batch-probe.out 2>&1; prc=$?
  O=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/c2/probe-out
  mkdir -p $O; cp /tmp/c2-batch-probe.out $O/$(basename $f .lean).out
  echo "(full output saved: $O/$(basename $f .lean).out, $(wc -c < /tmp/c2-batch-probe.out) bytes)"
  awk '/: error/{c=14} /: warning/{c=0} /depends on axioms/{print; next} c>0{print; c--}' /tmp/c2-batch-probe.out | head -c 150000
  echo "=== probe rc $prc $f"
done
