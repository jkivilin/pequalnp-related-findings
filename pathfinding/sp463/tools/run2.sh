cd "$(dirname "$0")/.."
PY=${PY:-python3}
least() { for D in $(seq $5 $4); do
    r=$(timeout 1200 $PY -I tools/hfdepth.py $1 $2 $D $3 out/res4.jsonl | grep -o '"result": "[A-Z]*"')
    if echo "$r" | grep -q '"SAT"'; then echo "$1 n=$2 $3 depth $D"; return; fi
    if [ -z "$r" ]; then echo "$1 n=$2 $3 D=$D TIMEOUT_OR_ERROR"; return; fi
  done; echo "$1 n=$2 $3 depth > $4"; }
: > out/res4.jsonl
# one representative per class under complement and input negation would suffice; all 32 are run as a self-check
for v in $(python3 -I -c "print(' '.join(format(i,'05b') for i in range(32)))"); do least sym:$v 4 plain 5 0; least sym:$v 4 hf 6 0; done
