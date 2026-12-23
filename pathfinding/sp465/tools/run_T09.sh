cd "$(dirname "$0")/.."
PY=${PY:-python3}
# T09 / T10: hazard-free depth against plain depth for one representative of every class of 3-input functions under
# permuting inputs, negating inputs and complementing the output (both depths are invariant under these).
python3 -I - > out/T09_jobs.txt <<'PYEOF'
import itertools
def img(f, p, neg, comp):
    g = 0
    for t in range(8):
        x = [(t >> i) & 1 for i in range(3)]
        y = [x[p[i]] ^ neg[i] for i in range(3)]
        g |= (((f >> (y[0] | y[1] << 1 | y[2] << 2)) & 1) ^ comp) << t
    return g
seen = set()
for f in range(256):
    orb = {img(f, p, ng, c) for p in itertools.permutations(range(3)) for ng in itertools.product((0, 1), repeat=3) for c in (0, 1)}
    r = min(orb)
    if r not in seen: seen.add(r); print('%02x %d' % (r, len(orb)))
PYEOF
: > out/T09.jsonl; : > out/T09.log
while read hex size; do
  for mode in plain hf; do
    for D in 0 1 2 3 4 5; do
      before=$(wc -l < out/T09.jsonl)
      timeout 600 $PY -I tools/hfdepth4.py tt:$hex 3 $D $mode out/T09.jsonl --order > /dev/null 2>> out/T09.err
      [ "$(wc -l < out/T09.jsonl)" = "$before" ] && { echo "$hex $mode D=$D ERROR" >> out/T09.log; break; }
      if tail -1 out/T09.jsonl | grep -q '"result": "SAT"'; then echo "$hex orbit $size $mode depth $D" >> out/T09.log; break; fi
    done
  done
done < out/T09_jobs.txt
cat out/T09.log
