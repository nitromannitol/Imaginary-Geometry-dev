#!/usr/bin/env bash
set -euo pipefail
run_root=$1
board=$2
slot=$3
source=$4
src="$source/.lake"
dst="$run_root/$slot/lean/.lake"
copy_snapshot() {
  local name=$1
  shift
  local rc=0
  # Keep the requested reserve during the private copy. The lead's build
  # and all worker tickets continue normally.
  local avail
  avail=$(df -B1 --output=avail "$run_root" | tail -1 | tr -d ' ')
  [[ "$avail" -gt 75161927680 ]] || { echo "Disk reserve reached before $slot/$name"; return 1; }
  nice -n 10 ionice -c3 rsync -a --stats "$@" > "$board/$slot-$name.log" 2>&1 || rc=$?
  if [[ "$rc" != 0 && "$rc" != 24 ]]; then tail -20 "$board/$slot-$name.log";return "$rc";fi
  printf '%s/%s: rsync status %s\n' "$slot" "$name" "$rc"
  df -h "$run_root" | tail -1
}
copy_snapshot packages "$src/packages/" "$dst/packages/"
copy_snapshot lib "$src/build/lib/" "$dst/build/lib/"
copy_snapshot ir --include='*/' --include='*.c' --include='*.c.hash' --exclude='*' "$src/build/ir/" "$dst/build/ir/"
