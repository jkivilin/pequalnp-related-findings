# Build first (see tools/BUILD.md). The default work cap lets the closure run to the end (size 19); a smaller OPSMAX stops earlier.
cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-8}
./bin/msize6 ${OPSMAX:-2e12} $(cut -d" " -f1 ${CEX:-out/T07_6_counterexamples.txt} | tr "\n" " ") > out/msize6.out 2>&1; cat out/msize6.out | tail -50
