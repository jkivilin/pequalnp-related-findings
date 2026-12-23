cd "$(dirname "$0")/.."
: > out/pdt1.jsonl
# controls: complete formula on N variables needs 2^N leaves and depth N in both modes (every clause is falsified by one point only)
for f in complete:2 complete:3 complete:4; do for m in ordinary parity; do python3 -I tools/pdt.py $f $m | tee -a out/pdt1.jsonl; done; done
# small targets, at most 7 variables
for f in php:2:1 php:3:2 tseitin:K3 tseitin:C4 tseitin:C5 tseitin:C6 tseitin:C7 tseitin:K4-e tseitin:K4 tseitin:theta tseitin:K23 tseitin:W4; do
  for m in ordinary parity; do timeout 3000 python3 -I tools/pdt.py $f $m | tee -a out/pdt1.jsonl; done
done
