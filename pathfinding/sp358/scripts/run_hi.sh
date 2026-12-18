#!/bin/bash
# Upper bounds for the instances whose exact search hit the cap: descending sizes, 120 s per size.
cd "$(dirname "$0")/.."
PY=/home/jussi/sources/pequalnp/pnp-tools/venv/bin/python3
run1() {
  extra=""; [ "$5" = mono ] && extra="--mono"
  timeout 800 nice $PY -I scripts/deletions_exact.py run $1 $2 $3 $4 probe/out_hi $extra --down $6 --cap 600 --cap-step 120 >> probe/out_hi/log.txt 2>&1 || echo "$1 $4 $5 TIMEOUT_OR_ERROR" >> probe/out_hi/log.txt
}
export -f run1; export PY
printf '%s\n' "m4_16_ltf 4 fee8 del gen 11,16" "m4_16_ltf 4 fee8 del mono 11,16" \
  "adjc5 5 ffeaf8c8 del gen 12,20" "adjc5 5 ffeaf8c8 del mono 12,20" | xargs -P 4 -L 1 bash -c 'run1 "$@"' _
echo ALLDONE >> probe/out_hi/log.txt
