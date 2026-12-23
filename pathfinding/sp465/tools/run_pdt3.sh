cd "$(dirname "$0")/.."
# 8-variable instances with the C engine. Table: 2^24 entries x 40 bytes = 671 MB, enough for all 7.9 million affine subspaces of F_2^8.
: > out/pdt3.jsonl
run() { for m in ordinary parity; do
    r=$(python3 -I tools/pdt2.py $1 dump | timeout 3000 bin/pdt8 $m 24 2>&1 | tail -1)
    echo "{\"formula\": \"$1\", \"result\": $r}" | tee -a out/pdt3.jsonl; done; }
# controls: complete formula on 2 variables lifted by inner product (256 leaves, depth 8); complete:4 lifted by xor
run lift:ip:complete:2; run lift:xor:complete:4
# pigeonhole 4 into 2 (PC4 at the next size)
run php:4:2
# gadgets on 2-variable bases at 8 variables: inner product (PC2-type question for a gadget parities should not see through)
run lift:ip:php:2:1; run lift:ip:chain:2
# 2-bit gadgets on 4-variable bases
for g in xor and or; do run lift:$g:chain:4; run lift:$g:tseitin:C4; done
# Tseitin on graphs with 8 edges (PC1, PC5)
for G in C8 K24 wheel4 K5-2e; do run tseitin:$G; done
