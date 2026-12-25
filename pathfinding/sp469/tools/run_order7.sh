cd "$(dirname "$0")/.."
python3 -I tools/order7.py > out/order7.out 2>&1; cut -c1-300 out/order7.out
