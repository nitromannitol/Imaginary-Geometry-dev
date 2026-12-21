#!/usr/bin/env bash
set -euo pipefail
run_root="$1"
board="$2"
cd "$run_root/lead/lean"
copy_pair() {
  local part="$1" source="$2"
  local f1="$board/$part.c1.fifo" f2="$board/$part.c2.fifo"
  mkfifo "$f1" "$f2"
  tar -xf "$f1" -C "$run_root/claude1/lean" > "$board/$part.c1.log" 2>&1 & p1=$!
  tar -xf "$f2" -C "$run_root/claude2/lean" > "$board/$part.c2.log" 2>&1 & p2=$!
  set +e
  tar -cf - "$source" 2> "$board/$part.archive.log" | tee "$f1" "$f2" >/dev/null
  local rc=$?
  wait "$p1"; local r1=$?
  wait "$p2"; local r2=$?
  set -e
  rm "$f1" "$f2"
  test "$r1" = 0 && test "$r2" = 0
  if [ "$rc" != 0 ]; then
    # The compiled cache is a snapshot of an active build; Lake validates
    # any stale or missing artifacts against each worker's own source.
    test "$part" = lib && test "$rc" = 1
    test -z "$(sed '/file changed as we read it/d' "$board/$part.archive.log")"
  fi
  echo "$part: independent extraction c1=$r1 c2=$r2 archive=$rc"
}
copy_pair packages .lake/packages
copy_pair lib .lake/build/lib
for idx in 1 2; do
  tree="$run_root/claude$idx/lean"
  ls -ld "$tree/.lake/packages" "$tree/.lake/build/lib"
  test -d "$tree/.lake/packages/mathlib/.lake/build/lib/lean"
  test ! -L "$tree/.lake/packages"
  test ! -L "$tree/.lake/build/lib"
  git -C "$tree" status --porcelain
done
