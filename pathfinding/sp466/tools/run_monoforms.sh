cd "$(dirname "$0")/.."
PY=${PY:-python3}
: > out/T07_6_mono_formulas.jsonl
$PY -I tools/t07_stage.py mono 6 out/T07_6_monoform_jobs.txt 0 $(wc -l < out/T07_6_monoform_jobs.txt) out/T07_6_mono_formulas.jsonl
echo "monotone formulas saved: $(grep -c '"formula"' out/T07_6_mono_formulas.jsonl) of $(wc -l < out/T07_6_monoform_jobs.txt); not satisfiable: $(grep -c UNSAT out/T07_6_mono_formulas.jsonl)"
