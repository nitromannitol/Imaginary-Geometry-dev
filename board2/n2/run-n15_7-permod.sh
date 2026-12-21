#!/usr/bin/env bash
set -u
BOARD="/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/n2"
PROBES="$BOARD/probes"
RC=0

run_mod() {
  local mod="$1"
  local probe="$2"
  echo "=== BUILD $mod ==="
  if lake build "$mod"; then
    echo "=== PROBE $mod ==="
    if lake env lean "$probe"; then
      echo "PASS $mod"
    else
      echo "FAIL_PROBE $mod"
      RC=1
    fi
  else
    echo "FAIL_BUILD $mod"
    RC=1
  fi
}

run_mod IGBlueprint.Lib.N15_7MissInterval "$PROBES/probe_N15_7MissInterval.lean"
run_mod IGBlueprint.Lib.N15_7OverOne      "$PROBES/probe_N15_7OverOne.lean"
run_mod IGBlueprint.Lib.N15_7Chamber      "$PROBES/probe_N15_7Chamber.lean"
run_mod IGBlueprint.Lib.N15_7FreeArc      "$PROBES/probe_N15_7FreeArc.lean"
run_mod IGBlueprint.Lib.N15_7Assembly     "$PROBES/probe_N15_7Assembly.lean"

echo "=== BUILD IGBlueprint.Lib.N15_7Root ==="
if lake build IGBlueprint.Lib.N15_7Root && lake build IGBlueprint.S15Arms; then
  echo "=== PROBE N15_7Root + S15Arms ==="
  if lake env lean "$PROBES/probe_N15_7Root.lean"; then
    echo "PASS N15_7Root+S15Arms"
  else
    echo "FAIL_PROBE N15_7Root+S15Arms"
    RC=1
  fi
else
  echo "FAIL_BUILD N15_7Root/S15Arms"
  RC=1
fi

echo "=== OVERALL RC=$RC ==="
exit $RC
