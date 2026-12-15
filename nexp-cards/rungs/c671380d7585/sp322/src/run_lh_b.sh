#!/bin/bash
# Part B random walks for the LH quantity; output in data/lh_b_m*_r*.txt
cd /home/jussi/sources/pequalnp/side-project322_workdir
for cfg in "8 4" "8 5" "9 4" "9 5" "9 6" "10 5" "10 6" "11 6" "11 7"; do
  set -- $cfg
  for seed in 1 2; do
    nice python3 -I src/s4_lh_search.py B $1 $2 30000 $seed 0.5 >> data/lh_b_m$1_r$2.txt
  done
done
