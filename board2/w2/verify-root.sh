#!/usr/bin/env bash
set -euo pipefail
board=$(realpath ../../board2/w2)
out="$board/root-verification/$(date -u +%Y%m%d-%H%M%S)"
mkdir -p "$out"
sha256sum IGBlueprint/S59Deck.lean IGBlueprint/Lib/N59_2{JoinedCalibration,MapSimple,MobiusSphere,DeckExterior,FreshTransition}.lean | tee "$out/sources.sha256"
printf 'import IGBlueprint.S59Deck\n#print axioms IGBlueprint.n59_2\n' > "$out/Root.lean"
for name in MapSimple MobiusSphere DeckExterior FreshTransition; do
  path="IGBlueprint/Lib/N59_2$name.lean"
  { printf 'import IGBlueprint.Lib.N59_2%s\n' "$name"; rg '^theorem [^ {(:]+' -o "$path" | sed 's/^theorem /#print axioms IGBlueprint.Lib.N59_2./'; } > "$out/$name.lean"
done
lake build IGBlueprint.Lib.N59_2MapSimple IGBlueprint.Lib.N59_2MobiusSphere IGBlueprint.Lib.N59_2DeckExterior IGBlueprint.Lib.N59_2FreshTransition IGBlueprint.S59Deck > "$out/root-build.log" 2>&1
rg 'Built IGBlueprint.S59Deck|Build completed' "$out/root-build.log"
for name in MapSimple MobiusSphere DeckExterior FreshTransition; do
  lake env lean "$out/$name.lean" > "$out/$name.log" 2>&1
  rg 'depends on axioms:' "$out/$name.log"
  if rg 'depends on axioms:' "$out/$name.log" | rg -v '\[propext, Classical.choice, Quot.sound\]'; then exit 1; fi
done
lake env lean "$out/Root.lean" > "$out/root-axioms.log" 2>&1
cat "$out/root-axioms.log"
rg -Fx "'IGBlueprint.n59_2' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/root-axioms.log"
lake build > "$out/full-build.log" 2>&1
rg 'Build completed' "$out/full-build.log"
printf 'exact logs %s\n' "$out"
