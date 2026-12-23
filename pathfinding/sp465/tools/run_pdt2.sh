cd "$(dirname "$0")/.."
: > out/pdt2.jsonl
run() { for m in ordinary parity; do timeout 3000 python3 -I tools/pdt2.py $1 $m | tee -a out/pdt2.jsonl; done; }
# base formulas alone (controls against batch 1 where they overlap)
for f in php:2:1 chain:2 chain:3 complete:2 complete:3 tseitin:K3; do run $f; done
# lifted, at most 7 variables
for g in xor and or; do for b in php:2:1 chain:2 chain:3 complete:2 complete:3 tseitin:K3; do run lift:$g:$b; done; done
for g in maj ind xor3; do for b in php:2:1 chain:2 complete:2; do run lift:$g:$b; done; done
