cd "$(dirname "$0")/.."
PY=${PY:-python3}
: > out/res_order.jsonl
# controls for the order rule: every n = 3 and n = 4 symmetric vector, hazard-free, at the depth just below and at the value found without the rule
$PY -I - <<'PYEOF' > out/order_jobs.txt
import re
d={}
for f,n in (('out/run1.log',3),('out/run2.log',4)):
    for l in open(f):
        m=re.match(r'sym:(\d+) n=%d hf depth (\d)'%n,l.strip())
        if m: d[(m.group(1),n)]=int(m.group(2))
for (v,n),k in sorted(d.items()):
    if k>0: print('sym:%s %d %d UNSAT'%(v,n,k-1))
    print('sym:%s %d %d SAT'%(v,n,k))
PYEOF
bad=0
while read f n D want; do
  got=$(timeout 900 $PY -I tools/hfdepth2.py $f $n $D hf out/res_order.jsonl --order | grep -o '"result": "[A-Z]*"' | grep -o '[A-Z]*"$' | tr -d '"')
  [ "$got" = "$want" ] || { echo "MISMATCH $f n=$n D=$D want $want got $got"; bad=$((bad+1)); }
done < out/order_jobs.txt
echo "controls done, mismatches $bad, cases $(wc -l < out/order_jobs.txt)"
# targets
for f in sym:100100 sym:010010 sym:001001; do
  timeout 3000 $PY -I tools/hfdepth2.py $f 5 5 hf out/res_order.jsonl --order || echo "$f D=5 TIMEOUT_OR_ERROR"
done
