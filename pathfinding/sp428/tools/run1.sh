#!/bin/bash
# child-order symmetry breaking: controls against the sp425 table and sp419, then the undecided cases
PY=${PY:-python3}
cd "$(dirname "$0")/.."
run() { timeout $5 $PY -I tools/fdepth2.py $1 $2 $3 $4 out/res.jsonl --order >> out/run1.out 2>&1; echo "$1 n=$2 D=$3 root=$4 exit $? $(date -u +%H:%M:%S)"; }
for spec in "par 3 3" "par 3 4" "par 4 3" "par 4 4" "maj 3 2" "maj 3 3" "thr:2 5 3" "thr:2 5 4" "maj 5 4" "maj 5 5" "mod3:0 5 4" "mod3:0 5 5" "mod3:2 5 4" "mod3:2 5 5" "thr:3 6 4" "thr:3 6 5" "par 5 4"; do
  set -- $spec; run $1 $2 $3 free 900
done
echo "controls done $(date -u +%H:%M:%S)"
run par 5 5 free 3600 &
run par 5 5 or 3600 &
run maj 7 5 free 3600 &
run mod3:0 6 5 free 3600 &
run mod3:0 6 6 free 3600 &
run thr:2 7 5 free 3600 &
run mod3:1 6 5 free 3600 &
run mod3:1 6 6 free 3600 &
wait
echo "done $(date -u +%H:%M:%S)"
