#!/bin/sh
# T3 (i)/(ii) driver: one fate job per (q, n); results appended to out/edge_q{q}.tsv
W=/home/jussi/sources/pequalnp/side-project352_workdir
q=$1
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4
for spec in 2000:200 5000:200 20000:150 50000:60 100000:30 200000:10; do
  n=${spec%%:*}; s=${spec##*:}
  fate run --mem 10G --name sp352 -- nice timeout 2400 python3 -I $W/scripts/edge_stats.py $q $n $s $((1000*q + n)) $W/out/edge_q$q.tsv
  echo "q=$q n=$n samples=$s exit=$? $(date -u +%H:%MZ)" >> $W/out/edge_runs.log
done
