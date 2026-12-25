# usage: run_probe.sh P TIMEOUT LOG F...     47 points, order P, the listed numbers of fixed points, one after another; one summary line per case in LOG
cd "$(dirname "$0")/.."
P=$1; T=$2; L=$3; shift 3
for f in "$@"; do bash tools/run_quot.sh $T 47 $P $f >> $L 2>&1; done
echo "done P=$P: $*" >> $L
