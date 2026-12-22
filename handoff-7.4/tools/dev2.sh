#!/usr/bin/env bash
# dev2.sh A B -- C D -- E : groups run one after another, modules of one group in parallel (PAR=2)
D=$(dirname "$0"); g=()
for x in "$@" --; do if [ "$x" = -- ]; then [ ${#g[@]} -gt 0 ] && PAR=2 bash $D/dev.sh "${g[@]}"; g=(); else g+=("$x"); fi; done
