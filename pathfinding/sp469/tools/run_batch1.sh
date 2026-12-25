# order 7 on 47 points (all numbers of fixed points), negative and positive controls, then order 5 on 47 points. One case after another; summary lines in out/batch1.log
cd "$(dirname "$0")/.."
run() { bash tools/run_quot.sh "$@" >> out/batch1.log 2>&1; }
for f in 5 12 19 26 33 40; do run 3600 47 7 $f; done
# negative controls with known answers: 22_5, 32_6 and 33_6 do not exist
run 600 22 11 0 1 5; run 600 22 5 2 1 5; run 600 22 3 1 1 5; run 600 22 7 1 1 5
run 1800 32 31 1 1 6; run 1800 32 5 2 1 6; run 1800 33 11 0 1 6; run 1800 33 3 0 1 6
# positive controls with block size 7: 45_7, 48_7, 49_7, 50_7 exist
run 1800 49 7 0; run 1800 45 5 0; run 1800 45 3 0; run 1800 50 5 0; run 1800 48 3 0; run 1800 57 7 1 1 8
for f in 2 7 12 17 22 27 32 37 42; do run 7200 47 5 $f; done
echo "batch1 finished" >> out/batch1.log
