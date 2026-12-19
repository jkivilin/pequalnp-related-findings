#!/bin/bash
# run.sh JOBFILE CAP PAR : glue.py on every line of JOBFILE, PAR at a time; CAP seconds per size.
cd "$(dirname "$0")"
PY=/home/jussi/sources/pequalnp/pnp-tools/venv/bin/python3
CAP=$2
run1() { nice $PY -I glue.py $1 $2 $3 $4 $5 out --max ${SMAX:-14} --cap $CAP $EXTRA >> out/log_$JF.txt 2>&1 || echo "$3 ERROR" >> out/log_$JF.txt; }
export -f run1; export PY CAP SMAX; export EXTRA="$4"; export JF=$(basename $1 .txt)
cat $1 | xargs -P $3 -L 1 bash -c 'run1 "$@"' _
echo ALLDONE >> out/log_$JF.txt
