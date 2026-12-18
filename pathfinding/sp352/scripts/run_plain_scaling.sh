#!/bin/sh
W=/home/jussi/sources/pequalnp/side-project352_workdir
export OPENBLAS_NUM_THREADS=3 OMP_NUM_THREADS=3
run() { fate run --mem 10G --name sp352 -- nice timeout 2400 python3 -I $W/scripts/plain_scaling.py $1 $2 $3 $W/out/plain_scaling_n$1.tsv
  echo "plain_scaling n=$1 graphs=$2 seed=$3 exit=$? $(date -u +%H:%MZ)" >> $W/out/plain_scaling_runs.log; }
case $1 in
 a) run 2000 40 11; run 5000 40 12; run 20000 25 13 ;;
 b) run 50000 15 14 ;;
 c) run 200000 6 15 ;;
esac
