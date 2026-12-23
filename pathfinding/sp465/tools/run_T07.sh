cd "$(dirname "$0")/.."
PY=${PY:-python3}
: > out/T07.jsonl; : > out/T07.log
while read hex orbit md; do
  D=$((md - 1))
  before=$(wc -l < out/T07.jsonl)
  timeout 900 $PY -I tools/fdepth5.py tt:$hex 5 $D free out/T07.jsonl --order > /dev/null 2>> out/T07.err
  if [ "$(wc -l < out/T07.jsonl)" = "$before" ]; then got=UNDECIDED; else got=$(tail -1 out/T07.jsonl | grep -o '"result": "[A-Z]*"' | grep -o '[A-Z]*"$' | tr -d '"'); fi
  echo "$hex orbit $orbit monotone depth $md; De Morgan formula of depth $D: $got" >> out/T07.log
done < out/T07_jobs.txt
echo "classes $(wc -l < out/T07.log): negations help (SAT) $(grep -c ': SAT' out/T07.log); do not help (UNSAT) $(grep -c ': UNSAT' out/T07.log); undecided $(grep -c UNDECIDED out/T07.log)"
grep ': SAT' out/T07.log | head
