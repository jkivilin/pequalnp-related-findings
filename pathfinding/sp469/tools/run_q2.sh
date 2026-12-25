# usage: run_q2.sh TIMEOUT V F   (one case of the quotient search for order 2, to stdout)
cd "$(dirname "$0")/.."
o=out/q2lin_V$2_F$3.out; t0=$(date +%s); timeout $1 ./bin/q2lin $2 $3 > $o 2>&1; echo "q2lin V=$2 F=$3 exit $? $(( $(date +%s) - t0 ))s: $(tail -1 $o | cut -c1-110)"
