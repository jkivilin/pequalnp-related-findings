cd "$(dirname "$0")/.."
PY=${PY:-python3}
python3 -I tools/T01_jobs.py > out/T01_jobs.txt
echo "instances: $(wc -l < out/T01_jobs.txt)"
: > out/T01.jsonl; : > out/T01.log
# cheapest first: by the depth to refute
sort -k3,3n out/T01_jobs.txt | while read name hex D; do
  before=$(wc -l < out/T01.jsonl)
  timeout 900 $PY -I tools/fdepth5.py tt:$hex 6 $D free out/T01.jsonl --order > /dev/null 2>> out/T01.err
  if [ "$(wc -l < out/T01.jsonl)" = "$before" ]; then got=UNDECIDED; else got=$(tail -1 out/T01.jsonl | grep -o '"result": "[A-Z]*"' | grep -o '[A-Z]*"$' | tr -d '"'); fi
  echo "$name deficit-depth $D: $got" >> out/T01.log
done
echo "DEFICITS (SAT): $(grep -c ': SAT' out/T01.log); additive (UNSAT): $(grep -c ': UNSAT' out/T01.log); undecided: $(grep -c UNDECIDED out/T01.log)"
grep ': SAT' out/T01.log | head
