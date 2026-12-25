cd "$(dirname "$0")/.."
python3 -I tools/slice_sizes.py "$1" > out/slice_sizes.out 2>&1; cat out/slice_sizes.out
