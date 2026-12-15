#!/bin/bash
# Reproduce the side-project-332 results.  Run from this directory.
# Python deps: ./venv (python-sat 1.9.dev27, sympy 1.14.0); system python3 3.14.4 + sympy 1.14.0.
# Heavy steps go through the shared allocator with an 8 GB cap.
set -e
cd "$(dirname "$0")"
R="fate run --mem 8G --name sp332-repro -- /usr/bin/time -v nice"
V=./venv/bin/python

# exact checker self-test (R6, R4, planted 7x7)
python3 -I checker.py --selftest
# 6x6 solutions: exact + independent sympy check
for f in solutions/m6_pruned.json solutions/m6_k3_simple.json; do
  python3 -I checker.py $f | tail -1; python3 -I verify_sympy.py $f | tail -1
done
# Lean (from the Mathlib project)
( cd ../pequalnp-proofs/lean && for f in M6 M6b; do
    fate run --mem 8G --name sp332-lean -- $HOME/.elan/bin/lake env lean ../../side-project332_workdir/lean/$f.lean
    fate run --mem 8G --name sp332-lean -- $HOME/.elan/bin/lake env lean ../../side-project332_workdir/lean/${f}_check.lean
  done )
# encodings validated against brute force
$R $V n2_sat.py 5 --nopos --validate 800
$R $V n2_sat.py 5 --nopos --n2star --validate 800
$R $V n2_sat.py 5 --nopos --formal --validate 600
$R $V validate_pos.py 4000
python3 -I test_fc_implies_fn2.py 3000
$R $V sc_sat.py 7 1 --nosym --assume planted7.json
# 5x5 searches (UNSAT claims) and 6x6 construction
$R $V sc_sat.py 5 5                                  # SC(5): UNSAT
$R $V sc_sat.py 5 5 --solver kissat404               # SC(5): UNSAT (second solver)
$R $V n2_sat.py 5 5000 --cegar --formal              # FC(5): UNSAT
$R $V n2_sat.py 5 5000 --cegar --formal --solver kissat404
$R $V n2_sat.py 5 5000 --cegar --formal --solver cadical195
$R $V n2_sat.py 5 5000 --cegar --formal --gen 4      # <=1 value-dependent star: UNSAT
$R $V n2_sat.py 5 5000 --cegar --formal --gen 0,2    # <=2: UNSAT
$R $V n2_sat.py 5 5000 --cegar --formal --gen 0,2,4  # <=3: UNSAT
$R $V n2_sat.py 5 5000 --cegar --formal --n2star --gen 0,1,2,3 --lex --solver kissat404  # <=4: UNSAT, 8204 s
$V lexcheck.py 3000                                  # lex-leader encoding vs brute force
# open case (all five stars value-dependent), no answer within 1-2.5 h per cube:
for ab in 1,1 2,1 2,2 3,1 3,2 4,1; do
  $R $V n2_sat.py 5 5000 --cegar --n2star --cube $ab --lex --solver kissat404
done
$V rank4_validate.py 2000                            # rank C = 4 consequences vs brute force
$R $V n2_sat.py 5 5000 --cegar --n2star --rank4 --lex --solver kissat404   # case rank C = 4
$R $V pos_only_sat.py 5                              # positives alone: SAT
$R $V sc_sat.py 6 1                                  # 6x6 construction
