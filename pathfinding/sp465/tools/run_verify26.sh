cd "$(dirname "$0")/.."
PY=${PY:-/home/jussi/sources/pequalnp/pnp-tools/venv/bin/python3}
python3 -I tools/verify26.py out/T07_6_counterexamples.txt | tee out/verify26.out
# exact monotone depth: a monotone formula of depth 5 for each (solver; the formula is re-evaluated in the tool)
: > out/T07_6_cx_mono5.jsonl
$PY -I tools/t07_stage.py mono 6 out/T07_6_cx_jobs.txt 0 $(wc -l < out/T07_6_cx_jobs.txt) out/T07_6_cx_mono5.jsonl
echo "monotone depth-5 formula exists for $(grep -c '"SAT"' out/T07_6_cx_mono5.jsonl) of $(wc -l < out/T07_6_cx_mono5.jsonl)"
