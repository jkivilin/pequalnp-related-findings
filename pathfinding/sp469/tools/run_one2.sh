# usage: run_one2.sh VARIANT TIMEOUT V P F [K]   one case to stdout (for tests); does not touch the logs of the running job
cd "$(dirname "$0")/.."
B=$1; T=$2; V=$3; P=$4; F=$5; K=${6:-7}; o=out/test_${B}_V${V}_K${K}_P${P}_F${F}.out
t0=$(date +%s); timeout $T ./bin/$B $V $P $F 1 $K > $o 2>&1; echo "$B V=$V K=$K P=$P F=$F exit $? $(( $(date +%s) - t0 ))s: $(tail -1 $o | cut -c1-110)"
