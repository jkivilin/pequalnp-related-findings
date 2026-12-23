cd "$(dirname "$0")/.."
PY=${PY:-python3}
for name in $(grep UNDECIDED out/T01.log | cut -d' ' -f1); do
  read nm hex D < <(grep "^$name " out/T01_jobs.txt)
  before=$(wc -l < out/T01.jsonl)
  timeout 3000 $PY -I tools/fdepth5.py tt:$hex 6 $D free out/T01.jsonl --order > /dev/null 2>> out/T01.err
  if [ "$(wc -l < out/T01.jsonl)" = "$before" ]; then got=UNDECIDED; else got=$(tail -1 out/T01.jsonl | grep -o '"result": "[A-Z]*"' | grep -o '[A-Z]*"$' | tr -d '"'); fi
  echo "$name deficit-depth $D (50-minute cap): $got" | tee -a out/T01_rest.log
done
