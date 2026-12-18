#!/bin/bash
# Runs deletions_exact.py on every job: kinds f and del, general (cap 600 s) and monotone (cap 300 s).
cd "$(dirname "$0")/.."
PY=/home/jussi/sources/pequalnp/pnp-tools/venv/bin/python3
while read name n tab; do
  echo "$name $n $tab f gen"; echo "$name $n $tab del gen"
  echo "$name $n $tab f mono"; echo "$name $n $tab del mono"
done < scripts/jobs.txt > probe/jobs_expanded.txt
run1() {
  if [ "$5" = mono ]; then extra="--mono --cap 300"; else extra="--cap 600"; fi
  timeout 900 nice $PY -I scripts/deletions_exact.py run $1 $2 $3 $4 probe/out $extra >> probe/out/log.txt 2>&1 || echo "$1 $4 $5 TIMEOUT_OR_ERROR" >> probe/out/log.txt
}
export -f run1; export PY
cat probe/jobs_expanded.txt | xargs -P 28 -L 1 bash -c 'run1 "$@"' _
echo ALLDONE >> probe/out/log.txt
