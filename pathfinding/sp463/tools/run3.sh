cd "$(dirname "$0")/.."
PY=${PY:-python3}
: > out/res5.jsonl
# n = 5: MOD3 residues (plain depth 5 by sp425) and MAJ_5 (plain 5; hazard-free = monotone depth)
for f in sym:100100 sym:010010 sym:001001 maj; do
  for D in 5 6; do timeout 3000 $PY -I tools/hfdepth.py $f 5 $D hf out/res5.jsonl || echo "$f D=$D TIMEOUT_OR_ERROR"; done
done
