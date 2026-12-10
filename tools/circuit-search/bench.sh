#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Benchmark cgp binaries on one core: generation rate, and time to first hit over many seeds.
# Usage: bench.sh rate TARGET K MODE SECONDS RUNS BIN...
#        bench.sh hit  TARGET K MODE LIMIT SEEDS BIN...
# CORE: CPU to pin to (default 2). JOBS: parallel runs for "hit", pinned to CPUs 0..JOBS-1.
# Run on an otherwise idle machine.
set -u
[ $# -ge 7 ] || { sed -n '3,7s/^# //p' "$0" >&2; exit 2; }
what=$1 target=$2 k=$3 mode=$4 secs=$5 runs=$6; shift 6
out=$(mktemp); trap 'rm -f "$out"' EXIT
median() { sort -g | awk '{v[NR]=$1} END {if (NR) print (NR%2 ? v[(NR+1)/2] : (v[NR/2]+v[NR/2+1])/2)}'; }
run() { CGP_SEED=$1 taskset -c "${CORE:-2}" "$2" "$target" "$k" "$secs" 1 "$out" "$mode"; }
case $what in
rate) # median generations per second; a run that ends early on a hit is not counted
  for bin in "$@"; do
    r=$(for s in $(seq 1 "$runs"); do run "$s" "$bin" | awk '/^found/ {f=1} /gens\/s=/ {split($0,a,"gens/s="); split(a[2],b," "); g=b[1]} /^timeout/ {print g}'; done | median)
    echo "${bin##*/} median_gens/s=$r"
  done ;;
hit) # median seconds to the first circuit; misses count as the limit
  for bin in "$@"; do
    t=$(seq 1 "$runs" | BIN=$bin T=$target K=$k M=$mode L=$secs JOBS=${JOBS:-1} CORE=${CORE:-2} \
        xargs -P "${JOBS:-1}" --process-slot-var=SLOT -I{} bash -c '
          cpu=$CORE; [ "$JOBS" -gt 1 ] && cpu=$SLOT
          f=$(mktemp)
          o=$(CGP_SEED={} taskset -c "$cpu" "$BIN" "$T" "$K" "$L" 1 "$f" "$M"); rm -f "$f"
          if h=$(grep -o "found after [0-9.]*" <<<"$o"); then echo "${h##* }"; else echo "$L miss"; fi')
    echo "${bin##*/} median_s=$(awk '{print $1}' <<<"$t" | median) misses=$(grep -c miss <<<"$t")/$runs"
  done ;;
*) echo "unknown: $what" >&2; exit 2 ;;
esac
