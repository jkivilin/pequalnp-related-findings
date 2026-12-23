cd "$(dirname "$0")/.."
PY=${PY:-python3}
: > out/T07_ctl5.jsonl; : > out/T07_6_pilot.jsonl
# control of the monotone switch against the exact 5-input monotone table (all 180 classes)
$PY -I tools/t07_stage.py ctl5 5 out/T07_jobs.txt 0 180 out/T07_ctl5.jsonl
echo "control: $(grep -c '"ok": true' out/T07_ctl5.jsonl) of $(wc -l < out/T07_ctl5.jsonl) classes agree with the table"
# pilot for timing: the first 100 classes with r = 3, 300 with r = 4 (lines 359..658), and the first 20 with r = 5 (lines 16037..16056)
$PY -I tools/t07_stage.py mono 6 out/T07_6_jobs.txt 0 100 out/T07_6_pilot.jsonl
$PY -I tools/t07_stage.py mono 6 out/T07_6_jobs.txt 359 659 out/T07_6_pilot.jsonl
$PY -I tools/t07_stage.py mono 6 out/T07_6_jobs.txt 16037 16057 out/T07_6_pilot.jsonl
python3 -I - <<'PYEOF'
import json
rows = [json.loads(l) for l in open('out/T07_6_pilot.jsonl')]
for d in (3, 4, 5):
    for res in ('SAT', 'UNSAT'):
        x = [r['sec'] for r in rows if r['depth'] == d and r['result'] == res]
        if x: print('depth', d, res, 'count', len(x), 'mean sec %.2f' % (sum(x) / len(x)), 'max sec %.2f' % max(x))
PYEOF
