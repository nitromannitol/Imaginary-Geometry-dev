#!/usr/bin/env bash
set -u -o pipefail
batch="$(cd "$(dirname "$0")" && pwd)"
result="$batch/next-results"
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

audit() {
    local phase="$1"
    shift
    local out="$result/$phase"
    python3 "$batch/verify-successes.py" "$@" --sources "$batch/sources.json" --output "$out" || return 1
    local lane
    for lane in 3_2 24_3; do
        if [[ -f "$out/probe-$lane.lean" ]]; then
            lake env lean "$out/probe-$lane.lean" 2>&1 | tee "$out/audit-$lane.log"
            if [[ ${PIPESTATUS[0]} != 0 ]]; then return 1; fi
            python3 "$batch/check-probes.py" "$out/names-$lane.txt" "$out/audit-$lane.log" || return 1
        fi
    done
}

mapfile -t prior < "$batch/prior-targets.txt"
lake build "${prior[@]}" 2>&1 | tee "$result/prior-build.log"
prior_rc=${PIPESTATUS[0]}
printf '%s\n' "$prior_rc" > "$result/prior-build.rc"
if [[ "$prior_rc" = 0 ]]; then
    audit prior --module-list "$batch/prior-targets.txt"
else
    audit prior --log "$result/prior-build.log"
fi
prior_audit_rc=$?
printf '%s\n' "$prior_audit_rc" > "$result/prior-audit.rc"

mapfile -t targets < "$batch/retry-targets.txt"
lake build "${targets[@]}" 2>&1 | tee "$result/retry-build.log"
retry_rc=${PIPESTATUS[0]}
printf '%s\n' "$retry_rc" > "$result/retry-build.rc"
if [[ "$retry_rc" = 0 ]]; then
    audit retry --log "$result/retry-build.log" --module-list "$batch/retry-targets.txt"
else
    audit retry --log "$result/retry-build.log"
fi
retry_audit_rc=$?
printf '%s\n' "$retry_audit_rc" > "$result/retry-audit.rc"
printf 'prior build=%s audit=%s; retry build=%s audit=%s\n' "$prior_rc" "$prior_audit_rc" "$retry_rc" "$retry_audit_rc"
if [[ "$prior_rc" != 0 || "$prior_audit_rc" != 0 || "$retry_rc" != 0 || "$retry_audit_rc" != 0 ]]; then exit 1; fi
