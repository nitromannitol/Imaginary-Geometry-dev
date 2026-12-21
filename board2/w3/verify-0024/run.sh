#!/usr/bin/env bash
set -u -o pipefail
batch="$(cd "$(dirname "$0")" && pwd)"
result="$batch/results"
mkdir -p "$result"
git rev-parse HEAD | tee "$result/head"
git rev-parse frozen-base | tee "$result/frozen-base"
python3 - "$batch/sources.json" <<'PY'
import hashlib,json,sys
from pathlib import Path
for fn,h in json.loads(Path(sys.argv[1]).read_text()).items():
    if hashlib.sha256(Path(fn).read_bytes()).hexdigest()!=h:
        raise SystemExit(f"Source differs from submitted hash: {fn}")
PY
if [[ $? != 0 ]]; then exit 1; fi
mapfile -t targets < "$batch/targets.txt"
lake build "${targets[@]}" 2>&1 | tee "$result/build.log"
build_rc=${PIPESTATUS[0]}
printf '%s\n' "$build_rc" > "$result/build.rc"
if [[ "$build_rc" == 0 ]]; then
    python3 "$batch/verify-successes.py" --module-list "$batch/targets.txt" --sources "$batch/sources.json" --output "$result/probes"
else
    python3 "$batch/verify-successes.py" --log "$result/build.log" --sources "$batch/sources.json" --output "$result/probes"
fi
probe_rc=$?
printf '%s\n' "$probe_rc" > "$result/probes.rc"
audit_rc=0
if [[ $probe_rc == 0 ]]; then
    for lane in 3_2 24_3; do
        out="$result/probes"
        if [[ -f "$out/probe-$lane.lean" ]]; then
            lake env lean "$out/probe-$lane.lean" 2>&1 | tee "$out/audit-$lane.log"
            lane_rc=${PIPESTATUS[0]}
            if [[ $lane_rc == 0 ]]; then
                python3 "$batch/check-probes.py" "$out/names-$lane.txt" "$out/audit-$lane.log"
                lane_rc=$?
            fi
            printf '%s\n' "$lane_rc" > "$out/audit-$lane.rc"
            if [[ $lane_rc != 0 ]]; then audit_rc=1; fi
        fi
    done
else
    audit_rc=1
fi
printf '%s\n' "$audit_rc" > "$result/audit.rc"
printf 'build=%s probes=%s audit=%s\n' "$build_rc" "$probe_rc" "$audit_rc"
if [[ "$build_rc" != 0 || "$audit_rc" != 0 ]]; then exit 1; fi
