#!/bin/sh
W=/home/jussi/sources/pequalnp/side-project352_workdir
export OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2
for spec in 2000:12:1 2000:12:2 5000:5:3 5000:5:4; do
  n=$(echo $spec | cut -d: -f1); g=$(echo $spec | cut -d: -f2); sd=$(echo $spec | cut -d: -f3)
  fate run --mem 10G --name sp352 -- nice timeout 2400 python3 -I $W/scripts/stability.py $n $g $((5000 + sd)) $W/out/stability_n${n}_s${sd}.tsv
  echo "stability n=$n graphs=$g seed=$sd exit=$? $(date -u +%H:%MZ)" >> $W/out/stability_runs.log
done
