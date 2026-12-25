# usage: run_one.sh TIMEOUT P FP FB    (one case, output to stdout)
cd "$(dirname "$0")/.."
PY=${PY:-python3}
timeout $1 $PY -I tools/cfg47.py $2 $3 $4; echo "exit $?"
