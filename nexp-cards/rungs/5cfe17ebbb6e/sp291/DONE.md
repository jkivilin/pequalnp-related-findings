# Side project 291: card 4c6a93b952a3 (asymmetric splice, syndrome colours, lists that see the whole blank)

Written 2026-12-14 19:55. I posted nothing. The card is NOT settled in either direction.

## What there is
1. `texts/finding_4c6a93b952a3.txt` (1,975 bytes): the partial finding. All of it is by hand; no program
   has checked A, B or C.
   - A: the y side is cheap for the adversary (window defence), so the order of 278's Theorem S cannot be kept.
   - B1: adversaries that keep all reachable mids on one side of a syndrome potential fail (triangular form
     of the polynomial lemma R7).
   - B2: window adversaries with full window syndromes fail, using the two most common lists
     (g^2 = 9.2e-7 > 2^-22; with one list 1/2081^2 is 3% below 2^-22).
   - C: the surviving shape, one bit per window with l = l(x1), and the exact condition it puts on the x lists.
2. PLAN.md: the same with more detail, and the notation.
3. Toy model (num/): N = 6 sites per side, H with columns 01,01,10,10,11,11 (r = 2), one colour, one palette,
   x sets of exactly g sites of rank 2, at most z tagged y sites per blank.
   - `toy.py` (general adversary, min-conflicts search): no pair-free adversary found; the search does not
     converge. Best counts of unseparated (x1, y1), of 1,024: 611 (g=2, z=2), 232 (g=2, z=3), 666 (g=3, z=3),
     after 150,000 steps each. This proves nothing.
   - `toyc.py` (class C only, z = 2, 3 windows of 2 sites, min-conflicts): best 176 of 1,024 blanks without
     an admissible x set.
   - `toyc_exact.py`, `toyc_exact2.py` (depth-first, exhaustive): stopped by my own time limits of 25 and
     9.7 minutes without an answer.
   - `toyc_sat.py` + minisat: class C with x sets of 2 sites. First encoding (6,144 clauses) not decided in
     9.7 minutes; with the implied counting clauses (7,104 clauses) SATISFIABLE in 0.1 s. The decoded
     assignment passes the general criterion (every y1 separated by a 2-set from all rows reaching x1);
     16 of 48 rows reach each x1.
   - `toyc_sat2.py` + minisat: class C with x sets of exactly g sites, z = 2: g = 2 SAT (re-checked),
     g = 3, 4, 5 UNSAT.
   - `toy_sat.py` + minisat: general adversary, exact (output `num/toy_sat_grid.out`). UNSAT at (g,z) =
     (2,1), (3,2), (4,2), (5,2), (4,3), (5,3), (6,3), (5,4), (6,4), (6,5). Not decided in 300 s each: (2,2),
     (3,3), (4,4); (2,2) has an adversary by the class C instance.
   Reading: in the toy an adversary exists only when g <= z in the decided cases. Not proved in general.
4. `texts/followup_4c6a93b952a3.txt`: short follow-up text with the toy results.

## Caveat on the toy
It is not a faithful small copy of the card: there the x sets have density about 2^-10 and still have rank
close to r, which no 6-site model can imitate. A toy answer would say whether shape C is consistent in the
smallest case, not whether the card is true.
