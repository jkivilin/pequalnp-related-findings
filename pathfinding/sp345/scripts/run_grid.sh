#!/bin/bash
# Usage: run_grid.sh GRIDFILE OUTFILE ; grid lines: "family args... | Bfrom Bto | tlim | tests(0/1)"
d=$(cd "$(dirname "$0")" && pwd)
grid=$1; out=$2
while IFS='|' read -r spec brange tlim tests; do
  [ -z "$spec" ] && continue
  set -- $brange; b0=$1; b1=$2
  for B in $(seq $b0 $b1); do
    name=$(echo $spec | tr ' ' _)_B$B
    inp=$(dirname "$out")/in/$name.txt
    t=""; [ "$(echo $tests)" = "1" ] && t="--tests"
    python3 -I "$d/formulas.py" $spec --B $B --tlim $(echo $tlim) $t > "$inp"
    { echo "=== $spec B=$B"; /usr/bin/time -f "maxrss_kb %M wall %e" "$d/${SEPDIM:-sepdim}" "$inp" 2>&1; } >> "$out"
    # stop the B loop once refuted: larger B is refuted too
    tail -n 30 "$out" | grep -q "refuted 1" && grep -q "=== $spec B=$B" "$out" && \
      awk -v s="=== $spec B=$B" 'f&&/^===/{exit} $0==s{f=1} f' "$out" | grep -q "refuted 1" && break
  done
done < "$grid"
echo DONE >> "$out"
