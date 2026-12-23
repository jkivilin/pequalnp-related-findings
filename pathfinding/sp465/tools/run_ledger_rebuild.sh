cd "$(dirname "$0")/.."
: > out/ledger.jsonl
python3 -I tools/dp_templates.py > /dev/null
python3 -I tools/dp_batch2.py > /dev/null
python3 -I tools/ledger_rows.py
python3 -I tools/ledger_rows.py
wc -l < out/ledger.jsonl
