cd "$(dirname "$0")/.."
PY=${PY:-python3}
: > out/kwsat.jsonl
# controls against known hazard-free depths: n = 3: {1} 4, {0,1} 3, {0} 2; n = 4: {0,3} 5 (the gap), {2} 4, {0,2} 5
for job in "3 1 3 UNSAT" "3 1 4 SAT" "3 0,1 2 UNSAT" "3 0,1 3 SAT" "3 0 2 SAT" "4 0,3 4 UNSAT" "4 0,3 5 SAT" "4 2 3 UNSAT" "4 2 4 SAT" "4 0,2 4 UNSAT" "4 0,2 5 SAT"; do
  set -- $job
  got=$(timeout 1200 $PY -I tools/kwsat.py $1 $2 $3 out/kwsat.jsonl | grep -o '"result": "[A-Z]*"' | grep -o '[A-Z]*"$' | tr -d '"')
  echo "control n=$1 weights $2 depth $3 expected $4 got ${got:-TIMEOUT_OR_ERROR}"
done
# targets: MOD3 on 5 inputs, residue 0 = {0,3}, residue 1 = {1,4}, residue 2 = {2,5}: depth 6 must exist; depth 5 is the question
for w in 0,3 1,4 2,5; do
  for d in 6 5; do
    got=$(timeout 3000 $PY -I tools/kwsat.py 5 $w $d out/kwsat.jsonl | grep -o '"result": "[A-Z]*"' | grep -o '[A-Z]*"$' | tr -d '"')
    echo "target n=5 weights $w depth $d got ${got:-TIMEOUT_OR_ERROR} $(date -u +%H:%M:%S)"
  done
done
