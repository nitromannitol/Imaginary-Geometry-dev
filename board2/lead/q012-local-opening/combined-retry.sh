#!/usr/bin/env bash
set -u
b=$(cd "$(dirname "$0")" && pwd)
bash "$b/verify.sh" > "$b/actual-retry.log" 2>&1
q12=$?
cat "$b/actual-retry.log"
printf 'Q012 rc=%s\n' "$q12"
bash "$b/../q014-quantum-relocation/verify.sh" > "$b/../q014-quantum-relocation/actual-verification.log" 2>&1
q14=$?
cat "$b/../q014-quantum-relocation/actual-verification.log"
printf 'Q014 rc=%s\n' "$q14"
((q12==0 && q14==0))
