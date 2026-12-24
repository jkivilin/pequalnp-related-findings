cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-8}
./bin/msize6 ${OPSMAX:-3e10} $(cut -d" " -f1 ../side-project466_workdir/out/T07_6_counterexamples.txt | tr "\n" " ") > out/msize6.out 2>&1; cat out/msize6.out | tail -50
