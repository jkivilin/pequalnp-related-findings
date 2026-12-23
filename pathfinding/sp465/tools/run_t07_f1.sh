cd "$(dirname "$0")/.."
PY=${PY:-python3}
: > out/T07_6_f1.jsonl
$PY -I - <<'PYEOF'
import sys, json
sys.argv = ['t07_stage.py', 'dm', '6', 'out/T07_6_f1.txt', '0', '1', 'out/T07_6_f1.jsonl']
src = open('tools/t07_stage.py').read().replace("ok, f = solve(TT, n, r, mode == 'mono')", "ok, f = solve(TT, n, r, True)")   # monotone, but keep the formula in the record
exec(compile(src, 't07_stage', 'exec'))
PYEOF
cat out/T07_6_f1.jsonl
