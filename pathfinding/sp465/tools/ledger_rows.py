#!/usr/bin/env python3
"""SP465: write out/ledger.jsonl in full: the table-batch rows (re-read, with a certification field added) plus one summary row per later statement.
The later rows are entered by hand from CONJECTURES.md; the evidence fields name the files that hold the computation."""
import json
old = [json.loads(l) for l in open('out/ledger.jsonl')]
rows = []
for r in old:
    # keep exactly the rows written by the table scripts (engine E-DP4 with ids ending in -0001 from those scripts); drop rows added by an earlier run of this script
    if r.get('engine') == 'E-DP4' and r['template'] in ('T12', 'T04', 'T07', 'T02', 'T01', 'T05', 'T06', 'T11', 'CTL', 'T11b', 'T11c', 'T13', 'T05b', 'T06b') and r['id'].endswith('-0001') and isinstance(r.get('date'), str) and 'ledger_rows' not in r.get('source', ''):
        r['certification'] = 'closure (exact tables of all functions of at most 4 inputs; no solver)'
        if r['template'] == 'T05b': r['status'] = 'holds on 3 inputs; FAILS at 4 inputs (see T05d)'
        rows.append(r)
def add(i, origin, statement, status, evidence, engine, cert):
    rows.append(dict(source='ledger_rows', id=i, template=i.split('-')[0], origin=origin, instance=statement, status=status, evidence=evidence, engine=engine, certification=cert, date='2026-12-23'))
add('T06c-0001', 'ours', 'if f is depth-saturated (least literal leaves at depth D(f) equals 2^D(f)) then D(f AND y) = D(f) + 1 for a fresh y; all n', 'holds (24 of 24 on 3 inputs); proved for all n', 'CONJECTURES.md (proof); out/ledger.jsonl T06b counts', 'E-DP4 + hand proof', 'hand proof, reviewed by another AI model')
add('T05d-0001', 'ours', 'for 4-input f depending on all inputs and not a parity: D(f XOR y) >= D(f) + 1', 'FAILS: 5 of 207 classes (464 functions) have D(f XOR y) = D(f)', 'out/T05d.log, out/T05d.jsonl', 'E-DEPTH (SAT, child-order rule)', 'the 5 counterexamples: formulas re-evaluated independently; the 202 others: solver answers')
add('T05c-0001', 'ours', 'D(f XOR y) = D(f) iff f = g XOR h with h free of a variable and max(D(g), D(h XOR y)) + 2 <= D(f) (4 inputs)', 'FAILS as an equivalence: explains 3 of the 5 classes, no false positive', 'tools/T05c.py', 'E-DP4', 'closure')
add('T05g-0001', 'ours', 'three size-based predictors of D(g XOR y) on 3-input g', 'FAILS: hold for 152, 138, 138 of 218', 'tools/T05g.py', 'E-DP4', 'closure')
add('T05h-0001', 'ours', 'D(g XOR y) = max(D(g) + 1, 4) for every non-parity g of 3 inputs', 'holds on 3 inputs; false in general (T05d)', 'tools/T05f.py', 'E-DP4', 'closure')
add('T03-0001', 'literature-shaped', 'L(f(g1, g2)) equals the composition bound for all 1000 triples of 2-input functions', 'holds (forced by the adversary bound: control)', 'tools/T03.py', 'E-DP4', 'closure')
add('T01-0002', 'literature (KRW, exact small-case form)', 'D(f o g) = D(f) + D(g) for 132 compositions on 6 inputs (all 3-input classes with AND, OR, XOR; AND, XOR with all 3-input classes)', 'holds, 132 of 132', 'out/T01.log, out/T01_rest.log, out/T01.jsonl; sp464', 'E-DEPTH (SAT, child-order rule)', 'solver answers (32 of sp464\'s 34 named cells also certified by closure in a review)')
add('T07-0002', 'ours', 'monotone depth = De Morgan depth for every monotone function of 5 inputs', 'holds', 'tools/mono5.py; out/T07.log; sp466 tools/chk466n5_review.py', 'closure (+ SAT, agreeing)', 'closure, by an independent review; rerun')
add('T07-0003', 'ours', 'monotone depth = De Morgan depth for every monotone function of 6 inputs', 'FAILS: exactly 26 of the 16,353 classes (13,260 functions) have De Morgan depth 4 < monotone depth 5, each with one negated literal; first: f = 0xe8a8e800e8888000; list in sp466', 'sp466 DONE.md; tools/t07_verify.py', 'SAT to find, closure to certify', 'the 26 classes: closure, no solver (formula re-evaluated, both lower bounds); completeness of the list: an independent exhaustive closure without solver or encoder (sp466 tools/gap.c), and 4,529 proof-checked refutations')
add('T07s-0001', 'ours', 'monotone formula size = De Morgan formula size (leaves; AND / OR of fan-in 2; no constants) for every monotone function of at most 5 inputs', 'holds: 0 of 7,579 non-constant monotone functions of 5 inputs have a smaller De Morgan formula; same at 3 and 4 inputs by tables', 'tools/T07s.py; tools/msize5.py; tools/dmsize5.c; out/dmsize5_k13.out', 'closure by size, no solver', 'exhaustive closure over all 2^32 truth tables up to size 13; control against the exact 4-input table: 63,852 agree, 0 disagree')
add('T07s-0002', 'ours', '(record) the largest monotone formula size of a monotone function of 6 inputs is 19; the 26 depth-gap classes of T07 have monotone sizes 11 to 15', 'computed', 'tools/msize6.c; out/msize6.out', 'closure by size, no solver', 'exhaustive; total equals the Dedekind number minus 2; not reviewed')
add('T09-0001', 'ours', 'hazard-free depth <= plain depth + 1 for every 3-input function', 'holds (gap 1 for one class of 14)', 'out/T09.log, out/T09.jsonl; sp463', 'E-HF (SAT, three-valued encoding)', 'solver answers; depth-0..4 plain values agree with the closure table')
add('T10-0001', 'ours', 'on 3 inputs only the multiplexer class has a hazard-free depth gap', 'holds', 'out/T09.log', 'E-HF', 'solver answers; class identity checked by hand')
add('PC1-0001', 'ours', 'Tseitin formulas on 2-connected multigraphs: the least parity decision tree has exactly #clauses leaves', 'holds (16 of 16); proved for 2-connected multigraphs; FALSE for general connected graphs', 'out/pdt1.jsonl, out/pdt2.jsonl, out/pdt3.jsonl; CONJECTURES.md (proof and correction)', 'E-PC1 (pdt.py, pdt.c)', 'exhaustive recursion (no solver) + hand proof, corrected after review')
add('PC6-0001', 'ours', 'same setting: least parity-tree depth = ceil(log2 #clauses)', 'holds (16 of 16); proved for 2-connected multigraphs', 'as PC1', 'E-PC1', 'exhaustive recursion + hand proof, corrected after review')
add('PC2-0001', 'ours', 'lifting by the indexing gadget: least parity-tree size = least ordinary-tree size', 'holds (2 of 2; tiny bases)', 'out/pdt2.jsonl', 'E-PC1', 'exhaustive recursion')
add('PC2b-0001', 'ours', 'inner-product gadget: parity queries give a small size gain and no depth gain', 'holds (2 of 2)', 'out/pdt3.jsonl', 'E-PC1 (pdt.c)', 'exhaustive recursion')
add('PC3-0001', 'ours', 'lifting by AND or OR: parity-tree size and depth equal the ordinary ones', 'holds (14 of 14)', 'out/pdt2.jsonl, out/pdt3.jsonl', 'E-PC1', 'exhaustive recursion')
add('PC4-0001', 'ours', 'pigeonhole: parity-tree size = ordinary-tree size', 'holds on 2 into 1, 3 into 2 and 4 into 2 (the last carries no information)', 'out/pdt1.jsonl, out/pdt3.jsonl', 'E-PC1', 'exhaustive recursion')
add('PC5-0001', 'ours', 'parity queries never reduce tree depth by more than 1', 'FAILS at 8 variables (Tseitin on the 4-rim wheel and on K5 minus two edges: 7 to 5)', 'out/pdt3.jsonl', 'E-PC1 (pdt.c)', 'exhaustive recursion')
add('ENG-0001', 'engine control', 'pdt.c reproduces all 88 records of the reference implementation pdt.py / pdt2.py', 'holds (88 of 88, including state counts)', 'out/accept_pdt.log', 'E-PC1', 'direct comparison')
with open('out/ledger.jsonl', 'w') as fh:
    for r in rows: fh.write(json.dumps(r) + '\n')
print(len(rows), 'rows written')
