# Second run: the cases that remain after Lemmas A, B, C and the order-5 results. Lines of the job list: VARIANT TIMEOUT V P F. DO NOT EDIT WHILE RUNNING.
cd "$(dirname "$0")/.."
J=out/joblist2.txt; : > $J
for f in 17 20 23 26 29; do echo "quot2 900 47 3 $f" >> $J; done                    # excluded by the counting lemma: computational record only
for f in 23 27 29 31 33 35; do echo "quot2 900 47 2 $f" >> $J; done
echo "quot2 ${CAP:-72000} 47 5 7" >> $J; echo "quot ${CAP:-72000} 47 5 7" >> $J            # independent check of the reduction for order 5, f = 7
for f in 14 11 8 5 2; do for b in quot2 quot; do echo "$b ${CAP:-72000} 47 3 $f" >> $J; done; done
for f in 25 21 19 17 15 13 11 9 7 5 3 1; do for b in quot2 quot; do echo "$b ${CAP:-72000} 47 2 $f" >> $J; done; done
wc -l < $J
xargs -P ${PAR:-24} -L 1 nice bash tools/run_case2.sh < $J
echo "all cases finished" >> out/cases2.log
