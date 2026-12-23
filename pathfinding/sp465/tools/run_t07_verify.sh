cd "$(dirname "$0")/.."
python3 -I tools/t07_verify.py "$(sed -n 1p out/T07_6_first_sat.txt)" "$(sed -n 2p out/T07_6_first_sat.txt)"
