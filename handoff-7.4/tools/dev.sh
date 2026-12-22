#!/usr/bin/env bash
# usage: dev.sh Mod1 Mod2 ... (N7_4 suffixes, in dependency order; checked sequentially or 2 in parallel with PAR=2)
set -uo pipefail
export PATH=$HOME/.elan/bin:$PATH
T=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/neon2/lean
B=/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/c6/dev
O=$B/ovl; R=$T/.lake/build/lib/lean; cd $T
mkdir -p $O/IGBlueprint/Lib $B/out
for f in $R/IGBlueprint/*; do b=$(basename $f); [ $b = Lib ] || ln -sfn $f $O/IGBlueprint/$b; done
[ -e $R/IGBlueprint.olean ] && ln -sfn $R/IGBlueprint.olean $O/IGBlueprint.olean
( cd $R/IGBlueprint/Lib; for f in *.olean; do [ -e $O/IGBlueprint/Lib/$f ] || ln -sfn $R/IGBlueprint/Lib/$f $O/IGBlueprint/Lib/$f; done
  for d in */; do d=${d%/}; [ -d $d ] && ln -sfn $R/IGBlueprint/Lib/$d $O/IGBlueprint/Lib/$d; done )
LP=$(lake env printenv LEAN_PATH); export LEAN_PATH=$O:$LP
one() {
  m=$1; src=IGBlueprint/Lib/N7_4$m.lean; s=$(date +%s)
  h=$(sha256sum $src | cut -c1-12); tmp=$B/out/$m.olean.tmp; rm -f $tmp
  lean --run $B/devlean.lean $src IGBlueprint.Lib.N7_4$m $tmp > $B/out/$m.log 2>&1; rc=$?
  if [ -e $tmp ]; then rm -f $O/IGBlueprint/Lib/N7_4$m.olean; mv $tmp $O/IGBlueprint/Lib/N7_4$m.olean; fi
  echo "DEV $m rc=$rc errors=$(grep -c 'error' $B/out/$m.log) sorries=$(grep -c "declaration uses" $B/out/$m.log) $(( $(date +%s)-s ))s src=$h"
}
n=0
for m in "$@"; do
  if [ "${PAR:-1}" = 2 ]; then one $m & n=$((n+1)); [ $n -ge 2 ] && { wait -n; n=$((n-1)); }; else one $m; fi
done
wait
