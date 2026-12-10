#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Run several cgp variants (and optionally ternary SAT) side by side; stop all on the first circuit.
# Usage: portfolio.sh TARGET K SECONDS THREADS_PER_VARIANT OUTDIR [SEEDS_DIR]
# TARGET must be monotone. SAT_NODES="10 11" adds monosat3.py runs with SAT_THREADS (default 3) each.
# PYTHON: interpreter with pycryptosat (default python3).
set -u
[ $# -ge 5 ] || { sed -n '3,6s/^# //p' "$0" >&2; exit 2; }
here=$(dirname "$(readlink -f "$0")")
target=$1 k=$2 secs=$3 th=$4 out=$5
seeds=(); [ -n "${6:-}" ] && seeds=("$6"/*.json)
mkdir -p "$out"; rm -f "$out"/*.json
run() { # name mode [seeds...]
  local name=$1 mode=$2 cgp; shift 2
  cgp=$("$here/build.sh" "$target" "$k" "$mode") || exit 2
  nice "$cgp" "$target" "$k" "$secs" "$th" "$out/$name.json" "$mode" "$@" >"$out/$name.log" 2>&1 &
}
run crit-random crit
run full-not-random full+not
if [ ${#seeds[@]} -gt 0 ]; then
  run crit-seeded crit "${seeds[@]}"
  run full-seeded full "${seeds[@]}"
  run weighted-not-seeded weighted+not "${seeds[@]}"
fi
for n in ${SAT_NODES:-}; do
  mkdir -p "$out/sat$n"
  nice "${PYTHON:-python3}" -I -B "$here/monosat3.py" "$target" "$secs" "${SAT_THREADS:-3}" "$out/sat$n" "$k" "$n" >"$out/sat$n.log" 2>&1 &
done
trap 'kill $(jobs -p) 2>/dev/null' EXIT
while [ -n "$(jobs -rp)" ]; do
  wait -n
  hit=$(find "$out" -name '*.json' -size +0 | head -n1)
  [ -n "$hit" ] && break
done
for f in "$out"/*.log; do echo "== ${f##*/}"; tail -n 3 "$f"; done
if [ -n "${hit:-}" ]; then echo "HIT: $hit"; exit 0; fi
echo "no circuit with at most $k gates"; exit 1
