cd "$(dirname "$0")/.."
PY=${PY:-python3}
python3 -I tools/T05d_jobs.py > out/T05d_jobs.txt
echo "classes: $(wc -l < out/T05d_jobs.txt)"
: > out/T05d.jsonl; : > out/T05d.log
while read rep orbit hex D; do
  before=$(wc -l < out/T05d.jsonl)
  timeout 900 $PY -I tools/fdepth5.py tt:$hex 5 $D free out/T05d.jsonl --order > /dev/null 2>> out/T05d.err
  if [ "$(wc -l < out/T05d.jsonl)" = "$before" ]; then got=TIMEOUT_OR_ERROR; else got=$(tail -1 out/T05d.jsonl | grep -o '"result": "[A-Z]*"' | grep -o '[A-Z]*"$' | tr -d '"'); fi
  echo "$rep orbit $orbit D(f)=$D  f XOR y at depth $D: $got" >> out/T05d.log
done < out/T05d_jobs.txt
echo "SAT (counterexamples to T05b among 4-input f): $(grep -c ': SAT' out/T05d.log); UNSAT: $(grep -c ': UNSAT' out/T05d.log); undecided: $(grep -c TIMEOUT out/T05d.log)"
grep ': SAT' out/T05d.log | head -20
