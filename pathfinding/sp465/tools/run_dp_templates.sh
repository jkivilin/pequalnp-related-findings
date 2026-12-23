cd "$(dirname "$0")/.."
: > out/ledger.jsonl
python3 -I tools/dp_templates.py
