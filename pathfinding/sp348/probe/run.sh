#!/bin/bash
# Runs monoexact.py on every job (n = 5 first), 16 at a time; 150 s per size, 60 s after the first open size.
cd "$(dirname "$0")"
PY=/home/jussi/sources/pequalnp/pnp-tools/venv/bin/python3
run1() { timeout 1500 nice $PY -I monoexact.py $1 $2 $3 out --max 13 --cap 150 >> out/log.txt 2>&1 || echo "$3 TIMEOUT_OR_ERROR" >> out/log.txt; }
export -f run1; export PY
cat jobs.txt | xargs -P 16 -L 1 bash -c 'run1 "$@"' _
echo ALLDONE >> out/log.txt
