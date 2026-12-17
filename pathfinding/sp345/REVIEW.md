# 345: Fable review (2026-12-17 15:12Z)

## What I checked, and what I did not
Read by me in papers/: Pang 2610.00837 Thm 1.1, Cor 1.3, Thm 7.2 with its proof paragraph (text), Def 8.1,
Prop 8.2 and the open problems (page image, printed p. 15); Braun 2609.23015 Thm 5.7, Thm 9.1 with its proof
by reference, Rem 9.3, Rem 9.4, Sec 9.1 (text); Xiao 2612.22450 abstract, Thm 1.1, "Use of AI tools" line;
Uezato-Sonoda 2612.06123 abstract and AI disclosure. Hub: statements of merged L-pcx-017, 027, 032, 036, 041,
042, 043, 049, 053 and docstrings of 054-075; Defs for LinEqSat, PCDerivable, cnfSystem, funPHPSystem,
IsRowLinear. Compiled lean/SP345.lean and lean/SP345Tseitin.lean myself: exit 0, no output.
Live cards read: 810097987478, ae6342909cfd, 40fb0a2bf171, 0a9947b626de, 5e2b854ceb56 (ask only).
NOT checked: the quotes from Pich-Santhanam, TR26-316, Davis-Robere, Conneryd, Krajicek and the other
search items; SP345Cards.lean (not compiled by me); #print axioms (not rerun); no script was rerun; D2 beyond
the lemmas listed.

## 1. Quotes and verdicts
- Pang Prop 8.2: the page image reads "B := max{0, n/2 - (D - w(F_n))}", terms with 1/B omitted when B = 0,
  middle term omitted if l = 2. D1 3d is right. (The proof uses B = floor(n/2 - (D - w(F))).)
- Pang Thm 7.2(d) as printed includes "both the complete graphs and bounded-maximum-degree (s, delta)
  boundary expanders", N+1 pigeons, N holes; the proof restricts the complete graph to a bounded-degree one.
  So my plan's "open: unary PHP in Res(xor)" was wrong. I agree with the verdict. Independent of Pang
  (a preprint), the merged hub has L-pcx-017 (not polynomially bounded, complete PHP) in Lean.
- Thm 9.1 direction: the theorem bounds dim U from above by (3S + |J|) * binomial, so a separated space gives
  a size lower bound. My plan's wording read the other way. I agree.
- Davis-Robere: on the quotes D1 gives (not re-read by me) it is a positive result that refutes the
  hypothesis "no system proves its own lower bounds". I agree; my plan's "barrier" came from the scout.
- All quotes I compared match the papers up to the ASCII normalization.

## 2. Cards
- C1 (AC0[p]-Frege definition): matches Def 8.1 as printed. Useful whether or not Xiao's claim holds.
  Placement: new proposal (definitions ruling).
- C2 (Tseitin definition + negative control): the statement is true, by hand: at each vertex the clause
  polynomials sum to the affine polynomial sum_e X_e + chi(v) (multilinear, agree on Boolean points); the sum
  over all vertices is the total charge 1; only axioms of degree <= d and additions are used. The hypothesis
  1 <= d is not needed. Placement: comment on 810097987478. Its proposed definition uses variables
  Sym2 (Fin n); ours uses G.edgeSet. Align to that card's type before offering the draft.
- C3 (exp(cn) for complete PHP): NOT stated on the merged hub, but it is a direct corollary of merged
  L-pcx-043 and L-pcx-053 (I checked the hypotheses by hand: s = n/s0, D = s/2 - 1 gives 2(D+1) <= s, and
  32 <= D, 2b <= D for large n; the factor 2 is absorbed). Call it a corollary card. Placement: comment or
  child under ae6342909cfd.
- C4 (bit-PHP exp(c 2^l)): not on the merged hub (L-pcx-036 has exp(n/(32768 l^2))). Bounded, medium.
  Placement: under ae6342909cfd. That card's ask still calls the unrestricted case "the open rung"; the
  merged L-pcx-036 closes it, which is worth one sentence there.
- C5 (Thm 9.1 with a covering family): matches Braun's statement as printed (D = max{2h+w, 4h+1},
  B = k(D+1), h(k+1)+1 <= v, bound (3S+|J|) C(v-h(k+1)-1+k, k)). The clause polynomial has the right sign
  for the hub's LinEqSat. Placement: new proposal citing L-pcx-041.
- C6 (Pang Cor 1.3 for linear clauses): FIX. The constant 2048 comes from Thm 1.1, which is stated for CNFs
  with D >= max{32, 8w}. Cor 1.3 (linear-clause axioms, D >= 32w) states only exp(Omega(D^2/n)). The card
  mixes the two. Replace the conclusion by "exists c > 0 ... Real.exp (c * D^2 / card V) <= pi.length", or
  say the constant is ours and unproved. Placement: under ae6342909cfd.
- C7 (Thm 5.7 range): Braun's range is 1 <= k <= B, 4(k-1) < n, 2B - 1 <= n; the card matches.
  Placement: new proposal citing L-pcx-032.
- C8: proofs compile. Low value; attach to C5.
- C9 (exact PC degree of functional PHP): do not post. No source was read; I recall the n/2 + 1 bound for
  PHP as tight (Razborov) but did not look it up.
- 40fb0a2bf171 (PC size from degree) is about PC itself; none of our cards belongs there.

## 3. D3
- Vacuity: h, k >= 1 give D >= 5 and B = k(D+1) >= 6; a nonzero space separated at degree B needs no
  degree-B refutation (Lean, separated_eq_bot_of_refutable). Correct. It is a size effect of small instances.
- But the proposal sentence overstates what was computed: unary PHP was run to n <= 6 only for the linear and
  functional bases; the CNF base only for n = 3, 4 (degrees 4, 5).
- Thresholds l = 21/22: floating point, k scanned on a 0.2 percent grid, dim L_k replaced by its top term,
  and only U = L_k inside Thm 5.7's range. Margins are -12.1 bits at l = 20 and +8.0 at l = 21, so I believe
  the threshold, but it is not exact. Wording fix: "with U = L_k in the range of Theorem 5.7, by a
  floating-point scan" wherever the threshold is stated (DONE.md says "its bit-PHP bound").
- "Never useful for complete unary PHP once n > 25": the arithmetic is right (re-derived: hk <= (n+1)/8,
  k <= (n+1)/12, rk/v <= (n+5)/(48n) < 1/40, binomial ratio < 2). Scope is narrower than D1's table says:
  (i) it covers the width-1 and functional bases only; (ii) it assumes refutation degree
  floor((n+1)/2) + 1 for all n, computed for n <= 6; (iii) other covering families (widths between 1 and n)
  are not covered. FIX in D1 section 8: "Thm 9.1 cannot give a nontrivial bound at all" -> "with the width-1
  or functional base, Thm 9.1 gives no information for n > 25 if the refutation degree stays
  floor((n+1)/2) + 1 (computed for n <= 6)".

## 4. Xiao and Uezato-Sonoda
- Xiao: single author, posted 14 Dec, claims a result open for decades; Lean covers "the unit-charge case"
  per the paper; "OpenAI Codex was used to assist in proving several auxiliary lemmas". Treat as a claim:
  cite with "unrefereed, claims", never as a premise, and do not mark AC0[p]-Frege for CNFs as settled in
  the plan. Cards whose value survives either way (C1, C2) come first.
- Uezato-Sonoda: its reference [10] is the October 2026 3-SAT preprint, so it appears to rest on the ETH
  refutation chain (I read only the abstract). Same treatment. For the plan it means only that a Frege
  lower bound for 3-CNFs could not be 2^(Omega(n)); superpolynomial bounds are untouched.

## 5. proposal.txt: exact fixes (re-measure bytes after editing; it is at 1,986)
- F1, finding 1: "with no degree-D PC refutation, D >= 32w [cited: Pang 2610.00837, Thm 1.1]" ->
  "with no degree-D PC refutation, D >= max{32, 8w} [cited: Pang 2610.00837, Thm 1.1]", and
  "the hub has it with 1024 for 2048 as L-pcx-042" -> "the hub has it with 1024 for 2048 under D >= 32w as
  L-pcx-042".
- F2, finding 3: replace by "The instances small enough for exact computation (bit-PHP n = 4, 8; unary PHP
  with CNF base n <= 4 and functional base n <= 6; Tseitin mod 2 and mod 3) have PC refutation degree at
  most 5, below the least degree 6 that Thm 9.1 uses, so the criterion cannot be tested on them [computed]."
- F3, card 3: "from L-pcx-043 and L-pcx-053" -> "a corollary of merged L-pcx-043 and L-pcx-053".
- F4, card 6: add "(constant not from the source)" or change the Lean statement as in C6 above.
- F5, Xiao line: "An unrefereed preprint from 14 Dec claims" -> "An unrefereed single-author preprint
  from 14 Dec claims".
- Direction is stated correctly in finding 2. Credit: Braun and Pang are cited by theorem; fine.
- The text lists seven cards; C8 and C9 are left out, which is right for C9.

## 6. Ranking after these findings, and 346
- Proof complexity stays first for what the hub can host, but my plan was out of date: the merged hub
  already has Braun's theorem, a CNF form of his criterion and Pang's degree-to-size relation for Res(xor).
  More Res(xor) cards (C3-C7) are consolidation, not pathfinding. The live frontier is AC0[p]-Frege, where
  a three-day-old claim exists. The Pich-Santhanam route offers nothing computable (its hypotheses are
  provability statements). So expected novelty on this line is lower than I ranked it; definitions (C1, C2)
  are the useful part.
- Order unchanged otherwise: explicit NP bounds, meta-complexity, magnification, algebraic.
- PATHFINDING.md Section 4 needs the three corrections of D1 section 8 (Davis-Robere, unary PHP, Thm 9.1
  direction) and "AC0[p]-Frege for CNFs: claimed 14 Dec, unrefereed". I do not write in pnp-tools.
- 346: run it, with one change: put the hub read (merged library and live board) first, before the
  literature step, since 345 showed the hub is ahead of the plan.
