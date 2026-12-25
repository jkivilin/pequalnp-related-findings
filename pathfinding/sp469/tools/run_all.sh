# All remaining cases, several at a time. Lines of the job list: VARIANT TIMEOUT V P F [K]
cd "$(dirname "$0")/.."
J=out/joblist.txt; : > $J
# by-hand excluded numbers of fixed points, as a computational record (moved-points-first variant; they end at once)
for f in 27 32 37 42; do echo "quot2 600 47 5 $f" >> $J; done
for f in 32 35 38 41 44; do echo "quot2 600 47 3 $f" >> $J; done
for f in 37 39 41 43 45; do echo "quot2 600 47 2 $f" >> $J; done
# controls: one more negative (33_6), and positives with block size 7 or 8
for b in quot quot2; do echo "$b 3600 33 3 0 6" >> $J; for c in "49 7 0" "45 5 0" "45 3 0" "50 5 0" "48 3 0" "48 2 0"; do echo "$b 3600 $c" >> $J; done; echo "$b 3600 57 7 1 8" >> $J; done
# the cases: order 5, then 3, then 2, both variants
for f in 2 7 12 17 22; do for b in quot quot2; do echo "$b ${CAP:-21600} 47 5 $f" >> $J; done; done
for f in 2 5 8 11 14 17 20 23 26 29; do for b in quot quot2; do echo "$b ${CAP:-21600} 47 3 $f" >> $J; done; done
for f in 1 3 5 7 9 11 13 15 17 19 21 23 25 27 29 31 33 35; do for b in quot quot2; do echo "$b ${CAP:-21600} 47 2 $f" >> $J; done; done
wc -l < $J
xargs -P ${PAR:-14} -L 1 nice bash tools/run_case.sh < $J
echo "all cases finished" >> out/cases.log
