#!/bin/bash
# Case split: one b2sat.py run per case, PAR in parallel, each with its own time limit.
# Usage: run_cubes.sh FUNC N R DEPTH PAR SECONDS TAG
B=..
PY=$B/pnp-tools/venv/bin/python3
cd $B/side-project421_workdir
func=$1 n=$2 r=$3 depth=$4 par=$5 secs=$6 tag=$7
# the cases assume a target invariant under all input permutations
case $func in mod3:*|thr:*|par) ;; *) echo "run_cubes.sh: only symmetric targets (mod3:, thr:, par)" >&2; exit 2 ;; esac
out=out/cubes_$tag; mkdir -p $out; : > $out/res.jsonl; : > $out/timeouts.txt
python3 -I tools/cubes.py $n $depth > $out/cubes.txt
# STRONG=1: add the minimum-circuit constraints (b2sat.py --strong). CASES=file: use that case list.
# SAMPLE=k: only k cases, chosen pseudo-randomly with a fixed seed (an estimate, not a proof)
if [ -n "${CASES:-}" ]; then cp "$CASES" $out/cubes.txt; fi
if [ -n "${SAMPLE:-}" ]; then
  mv $out/cubes.txt $out/all_cubes.txt
  shuf -n $SAMPLE --random-source=<(yes 421) $out/all_cubes.txt > $out/cubes.txt
fi
echo "$tag: $(wc -l < $out/cubes.txt) cases, start $(date -u +%H:%M:%S)"
export PY func n r secs out STRONG
one() {
  timeout $secs $PY -I tools/b2sat.py $func $n $r 0 $out/res.jsonl --sym ${STRONG:+--strong} --fix "$1" > /dev/null 2>&1
  [ $? -eq 124 ] && echo "$1" >> $out/timeouts.txt
}
export -f one
xargs -a $out/cubes.txt -P $par -I{} bash -c 'one {}'
python3 -I - $out <<'PYE'
import json, sys
d = sys.argv[1]
want = set(l.strip() for l in open(d + "/cubes.txt") if l.strip())
rs = [json.loads(l) for l in open(d + "/res.jsonl")]
got = {}
for r in rs: got.setdefault(r["fix"], set()).add(r["result"])
to = set(l.strip() for l in open(d + "/timeouts.txt") if l.strip())
unsat = {c for c in want if got.get(c) == {"UNSAT"}}
sat = {c for c in want if "SAT" in got.get(c, ())}
missing = want - set(got) - to
extra = set(got) - want
print(f"cases {len(want)}: UNSAT {len(unsat)}, SAT {len(sat)}, timed out {len(to & want)}, "
      f"missing {len(missing)}, results for unknown cases {len(extra)}; "
      f"solver seconds: sum {sum(r['sec'] for r in rs):.0f}, max {max([r['sec'] for r in rs] or [0]):.0f}")
print("VERDICT:", "every listed case UNSAT" if unsat == want and not extra else "NOT proved (a case is SAT, timed out, missing or failed)")
PYE
echo "$tag: end $(date -u +%H:%M:%S)"
