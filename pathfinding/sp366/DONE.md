# SP366 done: the depth thresholds above 365

Start 2026-12-19 09:29:27 UTC, end 2026-12-19 09:38:00 UTC (PROGRESS.md; times from date). Planner and executor:
Fable. A negative result with sources; all three expectations written in PLAN.md before reading
were met.

## Result
1. Threshold [cited, quoted in NOTES.md section 1]: Filmus-Pitassi-Santhanam Thm 3.1. Frege
   size s ==> AC0_{k+4}-Frege size 2^(O(k s^(O(C/k)))). Contrapositive and the authors' reading:
   a depth-d bound exp(n^(omega(1/d))) for a CNF ==> superpolynomial Frege lower bound. Never
   the converse. Constants are not stated in the paper.
2. The threshold applies to our system [Lean + by hand]: lean/Derived.lean proves double
   negation (both directions) and negated-flat-disjunction introduction as derived rules of
   the SP363 system; with the primitive rules this is a one-sided sequent calculus, depth + 1.
   The whole translation is by hand; only the three rules are Lean.
3. 365 against it [computed]: exponent (7/160)/d in N; excludes size N^k only for
   d <= about 0.04 ln N / ln ln N (table in NOTES.md section 3; tools/check_depth.py ALL OK).
4. Tseitin cannot cross [cited + by hand]: GIRS Thm 19 gives depth-d proofs of size
   2^(tw^(O(1/d))) poly for Tseitin mod 2; tw(G_b) = Theta(b); so exp(b^(Theta(1/d))) is the
   true shape for q = 2 in our system. For q = 3 the same shape holds only if Tseitin mod 3 has
   polynomial Frege proofs [mem, not read].
5. The method [by hand]: "local evaluation through D ==> ln S >= g(D, d)" cannot have g above
   D^(O(1)/d); a local evaluation is strictly stronger than a PC degree bound (depth 1 gives
   resolution size exp(D/const)).
6. Depth-1 citation for q = 3, open since the 365 review: settled by BGIP Cor. 21 plus the
   size-degree relation, as the paper itself says (quoted); encoding translation by hand.

## Files
- PLAN.md, PROGRESS.md, NOTES.md (quotes with file line numbers, arguments, PATHFINDING
  paragraph in section 8), texts/note.txt (1,890 bytes, ASCII).
- lean/Derived.lean (351 lines; lines 26-255 = Final.lean 6796-7025 of project 365, cmp
  identical), sha256 in lean/Derived.lean.sha256, logs/Derived.log: exit 0, five axiom prints,
  all [propext, Classical.choice, Quot.sound]. Compiled with
  fate run --mem 10G --name sp366 -- nice lake env lean. No sorry, no native_decide.
- tools/check_depth.py (self-contained, python3 -I), tools/check_depth.out.
- papers/: fps (author's page), girs (ECCC TR19-069), bgip (author's page), lnss (LIPIcs),
  hastad_risse (arXiv 2209.05839, fetched, not used). No repository was opened.

## Limits
- GIRS is Tseitin mod 2 with one variable per edge; the transfer to our two-indicator CNF
  (3 resolution steps per clause) and tw(G_b) = Theta(b) are by hand.
- Galesi-Lauria was not obtained; the tightness of the size-degree relation is quoted from
  Lagarde-Nordstrom-Sokolov-Swernofsky, and that the witnessing family has polynomial-size
  resolution refutations is [mem].
- Hastad (grids) and Pitassi-Rossman-Servedio-Tan were not read; nothing depends on them.
- That the 364/365 chain yields a local evaluation on G_b with D = L is from the chain's
  structure (prop32 applied to 362's construction); I did not re-read that part today and it
  is not a separately named theorem.
- Our system without MOD gates into PK (the other direction) was not checked.
- Nothing here is a new lower bound or uses ETH, SETH or k-Clique.

## Suggested next step (for the coordinator's judgment)
The decoder line is closed as a route: the shape is tight for Tseitin. What stays open and
checkable is the method on another formula: which known hard-for-AC0-Frege CNFs admit a local
evaluation with dim U >= dim V/2 at all (pigeonhole is the famous open case for AC0[p]-Frege).
Section 6 gives one necessary condition (resolution size >= exp(D/const)).
