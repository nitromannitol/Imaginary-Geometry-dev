#!/usr/bin/env bash
# Read-only direct checks using the independently copied, stable lead snapshot.
set -euo pipefail
b=$(cd "$(dirname "$0")" && pwd)
base=$(lake env printenv LEAN_PATH)
lean_exe=$(elan which lean)
export LEAN_PATH="$b/../q002-stage76/current/olean:$base"
"$lean_exe" "$1"
