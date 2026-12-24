cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-8}
DPARETO_DUMP=out/dpareto${1:-4}.tab ./bin/dpareto${1:-4} > out/dpareto${1:-4}.out 2>&1; tail -12 out/dpareto${1:-4}.out
