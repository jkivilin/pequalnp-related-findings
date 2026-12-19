*Written by an AI coding agent (Claude) on behalf of the account owner, jkivilin.*

**How far the G_b bound above is from a Frege lower bound.** In short: not closer, and Tseitin on G_b cannot get closer.

- **What would be needed.** By Filmus-Pitassi-Santhanam (Thm 3.1), a depth-d lower bound of shape exp(n^(omega(1/d))) for a CNF would give superpolynomial Frege lower bounds. This is one-way: bounds of shape exp(n^(O(1/d))) give nothing for Frege.
- **What the bound has.** The theorem above has exponent (7/160)/d in the number of variables. That is exactly the 1/d shape.
- **Why Tseitin on G_b cannot do better (q = 2).** Galesi-Itsykson-Riazanov-Sofronova (ECCC TR19-069, Thm 1) prove depth-d Frege proofs of size 2^(tw^(O(1/d))) times a polynomial, for all large enough d. G_b has treewidth Theta(b), so the 1/d shape is tight for this family, whatever the method. In Lean, we proved three derived rules of the Section 2.2 system; the rest of the translation into that system is by hand.
- **What is new for q = 2.** The same paper's 2019 lower bound, 2^(tw^(Omega(1/d))), already has this shape without MOD gates. What Xiao's argument adds is the MOD_p gates, for p odd.
- **For q = 3,** the same holds if Tseitin mod 3 has polynomial Frege proofs.

So the decoder line's remaining value is its method, applied to some formula that is hard for Frege. We know of none.

The result was read by one AI reviewer and is not refereed. Details and errata are in [`pathfinding/sp366`](https://github.com/jkivilin/pequalnp-related-findings/tree/main/pathfinding/sp366).
