# usage: run_case.sh VARIANT TIMEOUT V P F [K]    VARIANT = quot (fixed points numbered first) or quot2 (moved points first); one summary line appended to out/cases.log
cd "$(dirname "$0")/.."
B=$1; T=$2; V=$3; P=$4; F=$5; K=${6:-7}
# values of F excluded by the counting lemma (NOTES.md Section 9) get a short cap: they are run only as a computational record
if [ "$V" = 47 ] && { { [ "$P" = 3 ] && [ "$F" -ge 17 ]; } || { [ "$P" = 2 ] && { [ "$F" = 23 ] || [ "$F" -ge 27 ]; }; }; }; then T=900; fi
o=out/${B}_V${V}_K${K}_P${P}_F${F}.out
t0=$(date +%s); timeout $T ./bin/$B $V $P $F 1 $K > $o 2>&1; rc=$?
echo "$B V=$V K=$K P=$P F=$F exit $rc $(( $(date +%s) - t0 ))s: $(tail -1 $o | cut -c1-120)" >> out/cases.log
