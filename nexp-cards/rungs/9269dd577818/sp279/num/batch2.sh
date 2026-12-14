#!/bin/bash
# Project 279: local searches at and beyond N = (K-1) m (run under fate). Output: num/batch2_*.out
cd /home/jussi/sources/pequalnp/side-project279_workdir
run() { timeout "$1" ./num/anneal $2 $3 $4 $5 $6 > num/batch2_N$2_m$3_K$4_s$6.out 2>&1 & }
run 1500 12 4 4 100000 1
run 1500 12 4 4 100000 2
run 1500 11 4 4 100000 1
run 1500 10 4 4 100000 1
run 600 10 3 4 400000 1
run 600 10 3 4 400000 2
run 600 11 3 4 400000 1
run 300 7 3 3 2000000 1
run 300 8 3 3 2000000 1
run 300 9 4 3 2000000 1
run 300 8 4 3 2000000 1
run 300 3 2 2 100000 1
run 300 4 3 2 100000 1
run 600 11 5 3 300000 1
run 600 10 5 3 300000 1
wait
for f in num/batch2_*.out; do echo "$f: $(tail -3 $f | tr '\n' ' ' | cut -c1-260)"; done > num/batch2.summary
date +%H:%M >> num/batch2.summary
