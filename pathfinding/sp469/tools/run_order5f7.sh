cd "$(dirname "$0")/.."
python3 -I tools/order5f7.py > out/order5f7.out 2>&1; cut -c1-400 out/order5f7.out
