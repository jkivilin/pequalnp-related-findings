cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-8}
./bin/dmsize5 ${1:-7} out/msize5.txt out/fsize4.raw > out/dmsize5_k${1:-7}.out 2> out/dmsize5_k${1:-7}.err; cat out/dmsize5_k${1:-7}.out | tail -14; tail -3 out/dmsize5_k${1:-7}.err
