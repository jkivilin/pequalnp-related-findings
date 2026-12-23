cd "$(dirname "$0")/.."
for n in 2 3 4; do python3 -I tools/dp4.py $n; done
