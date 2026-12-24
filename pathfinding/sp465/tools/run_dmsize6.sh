# usage: run_dmsize6.sh KMAX HASHBITS     (first writes the monotone size list if it is missing)
cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-8}
if [ ! -s out/msize6_all.txt ]; then MSIZE6_DUMP=out/msize6_all.txt ./bin/msize6 2e12 > out/msize6_full.out 2>&1; fi
wc -l < out/msize6_all.txt
./bin/dmsize6 ${1:-8} ${2:-27} out/msize6_all.txt > out/dmsize6_k${1:-8}.out 2>&1; tail -16 out/dmsize6_k${1:-8}.out
