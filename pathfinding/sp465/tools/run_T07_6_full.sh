cd "$(dirname "$0")/.."
PY=${PY:-python3}
cp out/T07_6_jobs.txt out/T07_6_round0.txt
: > out/T07_6_summary.log
for k in 0 1 2 3; do
  jobs=out/T07_6_round$k.txt; n=$(wc -l < $jobs)
  [ "$n" = 0 ] && break
  : > out/T07_6_mono_$k.jsonl; : > out/T07_6_dm_$k.jsonl
  # monotone formula at the current depth?
  $PY -I tools/t07_stage.py mono 6 $jobs 0 $n out/T07_6_mono_$k.jsonl
  python3 -I -c "
import json
rows=[json.loads(l) for l in open('out/T07_6_mono_$k.jsonl')]
open('out/T07_6_cand_$k.txt','w').write(''.join('%s %d\n'%(r['tt'],r['depth']) for r in rows if r['result']=='UNSAT'))
print('round $k: classes', len(rows), 'monotone SAT (settled, M = D):', sum(r['result']=='SAT' for r in rows), 'monotone UNSAT (candidates):', sum(r['result']=='UNSAT' for r in rows), 'max sec %.1f' % max(r['sec'] for r in rows))" | tee -a out/T07_6_summary.log
  c=$(wc -l < out/T07_6_cand_$k.txt)
  [ "$c" = 0 ] && break
  # De Morgan formula at the same depth for the candidates?
  $PY -I tools/t07_stage.py dm 6 out/T07_6_cand_$k.txt 0 $c out/T07_6_dm_$k.jsonl
  python3 -I -c "
import json
rows=[json.loads(l) for l in open('out/T07_6_dm_$k.jsonl')]
sat=[r for r in rows if r['result']=='SAT']
open('out/T07_6_round$((k+1)).txt','w').write(''.join('%s %d\n'%(r['tt'],r['depth']+1) for r in rows if r['result']=='UNSAT'))
print('round $k: candidates', len(rows), 'De Morgan SAT = COUNTEREXAMPLES:', len(sat), 'De Morgan UNSAT (go one level up):', len(rows)-len(sat), 'max sec %.1f' % max(r['sec'] for r in rows))
for r in sat[:20]: print('  COUNTEREXAMPLE', r['tt'], 'De Morgan depth', r['depth'], '< monotone depth;', r['formula'])" | tee -a out/T07_6_summary.log
done
