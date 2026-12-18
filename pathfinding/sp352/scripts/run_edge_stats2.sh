#!/bin/sh
# T3 (i)/(ii) extension: more samples at n = 2*10^4, and larger n. Same output files (new header line per run).
W=/home/jussi/sources/pequalnp/side-project352_workdir
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4
run() { fate run --mem 10G --name sp352 -- nice timeout 2400 python3 -I $W/scripts/edge_stats.py $1 $2 $3 $4 $W/out/edge_q$1.tsv
  echo "q=$1 n=$2 samples=$3 seed=$4 exit=$? $(date -u +%H:%MZ)" >> $W/out/edge_runs.log; }
case $1 in
 a) run 2 20000 1000 92 ; run 2 500000 8 95 ;;
 b) run 3 20000 600 93 ; run 3 200000 8 96 ;;
 c) run 5 20000 600 94 ; run 5 200000 8 97 ;;
esac
