# usage: run_cfg47.sh P TIMEOUT    runs all pairs (fixed points, fixed blocks) for the prime P; results appended to out/cfg47_pP.log
cd "$(dirname "$0")/.."
PY=${PY:-python3}; P=$1; T=${2:-600}
for fp in $(seq $((47 % P)) $P 47); do for fb in $(seq $((47 % P)) $P 47); do timeout $T $PY -I tools/cfg47.py $P $fp $fb >> out/cfg47_p$P.log 2>&1; rc=$?; [ $rc = 124 ] && echo "p=$P fp=$fp fb=$fb TIMEOUT after $T s" >> out/cfg47_p$P.log; done; done
grep -c UNSAT out/cfg47_p$P.log; grep -c "SAT .* recheck" out/cfg47_p$P.log; grep -c TIMEOUT out/cfg47_p$P.log
