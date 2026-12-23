cd "$(dirname "$0")/.."
PY=${PY:-python3}
: > out/res.jsonl
least() { # func n mode maxD
  for D in $(seq 0 $4); do
    r=$(timeout 900 $PY -I tools/hfdepth.py $1 $2 $D $3 out/res.jsonl | grep -o '"result": "[A-Z]*"')
    if echo "$r" | grep -q '"SAT"'; then echo "$1 n=$2 $3 depth $D"; return; fi
    if [ -z "$r" ]; then echo "$1 n=$2 $3 D=$D TIMEOUT_OR_ERROR"; return; fi
  done; echo "$1 n=$2 $3 depth > $4"; }
# controls: MUX plain 2, hazard-free 3 (needs the consensus term); MAJ_3 both 3 (monotone); parity: equal by definition
least mux 3 plain 4; least mux 3 hf 4
least maj 3 plain 4; least maj 3 hf 4
least par 3 plain 5; least par 3 hf 5
for v in $(python3 -I -c "print(' '.join(format(i,'04b') for i in range(16)))"); do least sym:$v 3 plain 5; least sym:$v 3 hf 5; done
