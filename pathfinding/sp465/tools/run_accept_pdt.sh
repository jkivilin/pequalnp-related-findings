cd "$(dirname "$0")/.."
python3 -I tools/accept_pdt.py
grep -c OK out/accept_pdt.log; grep MISMATCH out/accept_pdt.log | head -5
