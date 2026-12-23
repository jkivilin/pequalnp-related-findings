cd "$(dirname "$0")/.."
PY=${PY:-python3}
: > out/e2.jsonl; : > out/e2.log
while read name n hex; do
  for D in 1 2 3 4 5 6; do
    before=$(wc -l < out/e2.jsonl)
    timeout 1500 $PY -I tools/fdepth5.py tt:$hex $n $D free out/e2.jsonl --order > /dev/null 2>> out/e2.err
    after=$(wc -l < out/e2.jsonl)
    if [ "$after" = "$before" ]; then echo "$name D=$D TIMEOUT_OR_ERROR" | tee -a out/e2.log; break; fi
    if tail -1 out/e2.jsonl | grep -q '"result": "SAT"'; then echo "$name depth $D" | tee -a out/e2.log; break; fi
    [ "$D" = 6 ] && echo "$name depth > 6" | tee -a out/e2.log
  done
done < <(cat out/e2_ctl.txt out/e2_jobs.txt)
