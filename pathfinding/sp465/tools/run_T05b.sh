cd "$(dirname "$0")/.."
PY=${PY:-python3}
: > out/T05b.jsonl; : > out/T05b.log
while read name n hex D want; do
  before=$(wc -l < out/T05b.jsonl)
  timeout 3000 $PY -I tools/fdepth5.py tt:$hex $n $D free out/T05b.jsonl --order > /dev/null 2>> out/T05b.err
  if [ "$(wc -l < out/T05b.jsonl)" = "$before" ]; then got=TIMEOUT_OR_ERROR; else got=$(tail -1 out/T05b.jsonl | grep -o '"result": "[A-Z]*"' | grep -o '[A-Z]*"$' | tr -d '"'); fi
  echo "$name n=$n D=$D expected $want got $got $(date -u +%H:%M:%S)" | tee -a out/T05b.log
done < out/T05b_jobs.txt
