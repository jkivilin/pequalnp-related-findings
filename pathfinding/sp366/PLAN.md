# Project 366 plan (Fable, 2026-12-19 11:28 EET / 09:28Z): the depth thresholds above 365

Planner and executor: Fable (executor rule: r_all 1.02 > r_fable 0.97). Review: one Opus reader
after, run by the coordinator.

## Question
365 proves, for Tseitin mod q on Xiao's G_b in the printed Section 2.2 system,
    floor(b^(7/80)/(2*10^11)) < 100(p+1)((p-1) ceil(4 ln(4S+4)))^d,
i.e. S >= exp(b^(c/d)/const) with c = 7/80. Proof complexity has its own magnification-type
threshold: a bounded-depth lower bound whose exponent decays slower than 1/d gives a Frege lower
bound, and Frege lower bounds are the step toward NP != coNP. The project answers, with sources
and explicit constants:
  Q1. What exactly is the threshold (statement, constants, which depth-d system)?
  Q2. How far is 365's inequality from it, as a function of d and S?
  Q3. Can ANY method cross it for Tseitin formulas, or is the shape exp(b^(Theta(1/d))) tight
      for this family, so that the threshold needs a different formula?
  Q4. Is the per-layer loss of a log S factor forced by the local-evaluation method itself
      (Proposition 3.2), independent of the formula?
My expectation, stated before reading: Q2 "identically satisfied once d >= c ln b / ln ln S";
Q3 "tight in shape, Tseitin cannot cross" (Tseitin has polynomial-size Frege proofs, which
flatten to depth d); Q4 "forced". If so, the result is a negative one with exact numbers: 365 and
the whole decoder line give nothing toward the threshold, and the line's remaining value is the
method, not the formula. A surprise in Q3 or Q4 would be worth more.

## Why this and not something else
- It is the coordinator's suggested option and the only place where 365 touches a
  "small gap => large consequence" statement.
- Not found in the merged library (grep Filmus, treewidth) or on the live board (search
  "Filmus", "depth-d Frege", "bounded-depth Frege", "treewidth": only our own cards).
- Not done in 345-365: 349 VERDICT.md has one [mem] line on resolution size q^O(b) for G_b; nothing
  on depth reduction.
- Checkable: Q1 is a quote; Q2 is arithmetic; Q3 is a cited upper bound plus a simulation
  argument into our system; Q4 is a by-hand argument about Prop 3.2 that can be tested against
  a formula with known short proofs (below).

## Sources to read (papers only; nothing from repositories)
All [mem] until read in step 1; exact titles and theorem numbers to be confirmed.
- Filmus, Pitassi, Santhanam, "Exponential lower bounds for AC0-Frege imply superpolynomial
  Frege lower bounds" (ICALP 2011 / ToCT): Frege size s => depth-d Frege size exp(s^(O(1/d))).
- Galesi, Itsykson, Riazanov, Sofronova, "Bounded-depth Frege complexity of Tseitin formulas for
  all graphs" (MFCS 2019): size 2^(tw(G)^(Theta(1/d))) for depth d, mod 2.
- Hastad, "On small-depth Frege proofs for Tseitin for grids" (FOCS 2017), and
  Pitassi-Rossman-Servedio-Tan (STOC 2016): the AC0-Frege depth frontier log n / log log n.
- Urquhart 1987 / Ben-Sasson-Wigderson 2001 (resolution, q = 2), Buss-Grigoriev-Impagliazzo-
  Pitassi 2001 (mod q Tseitin in PC): to settle the depth-1 citation left open in the 365
  review (q = 3, one-hot encoding).
- Xiao arXiv 2612.22450 (have it): Prop 3.2 proof, Sections 3.2-3.3, for Q4.
- Galesi-Lauria (optimality of size-degree trade-offs for PC) or an equivalent source: a CNF of
  constant width with polynomial-size resolution refutations and PC degree Omega(sqrt n), for
  step 5.

## Steps, each with its test
1. Read and quote (sentence before and after) the threshold theorem and the Tseitin upper
   bound. Test: QUOTES.md has the statements with page or theorem numbers; every [mem] above is
   either confirmed, corrected or marked "not found".
2. Q1/Q2 by hand: write the threshold as an inequality in (N, d, S); put 365's inequality next
   to it; compute, for S = N^k and for S = exp(N^eps), the depth range where 365 says anything
   and the depth where a Frege consequence would start. Test: a table, and a single
   self-contained python3 -I script reproducing every number.
3. Q3, simulation: does a depth-d AC0-Frege (or Tait-style) proof translate into the Section 2.2
   system as formalized in SP363 (disjunction and negation only, depth counts disjunctions,
   cut on arbitrary formulas, merge on whole lines) with depth d + O(1) and polynomial size
   growth? By hand, rule by rule, against Final.lean 6802-7025. Test: a rule table with the
   depth cost of each simulated rule; any rule that cannot be simulated is named. 363's second
   reader has the resolution case (res_sim); this extends it.
4. Q3, conclusion: upper bound for Tseitin mod 2 on G_b at depth d in our system, from step 1's
   theorem plus step 3 (needs tw(G_b); G_b has a K_b minor and a width-O(b) layout: by hand).
   For q = 3 say plainly whether the cited upper bound covers it. Compare exponents: 7/(80 d)
   below, O(1)/d above. Test: the two bounds in one line with every constant sourced.
5. Q4: Prop 3.2 at depth 1 says a width-3 CNF with a local evaluation through degree D and
   dim U >= dim V/2 has no resolution refutation of size below exp(D/const). So a constant-width
   CNF with polynomial-size resolution refutations and large PC degree has NO such local
   evaluation beyond D = O(log n) although its PC degree is large: local evaluation is strictly
   stronger than a PC degree bound, a size-type measure. Write this out with the cited
   formula (width must be <= 3 or the 350 constant-width form of Prop 3.2 must be used: check
   which). Then the per-layer loss: where in the proof of Prop 3.2 the factor (p-1) ceil(4 log(4S+4))
   enters, and whether a formula-independent argument shows it cannot be removed (the circuit
   analogue: Razborov-Smolensky gives exp(n^(1/(2d))) and parity/majority upper bounds match).
   Test: either a proof sketch that the loss is forced, with the upper-bound family named, or an
   honest "not shown".
6. Optional Lean, only if steps 3-5 produce a short exact statement worth pinning: the depth-1
   corollary of SP363.prop32 as a named theorem "local evaluation => resolution-size bound" on
   the SP363 types (copy of the 363 file above a marker line, as before). No sorry, standard
   axioms, compiled with fate run --mem 10G --name sp366 -- nice lake env lean.
7. Write DONE.md (measured times), NOTES.md, a hub text <= 2000 bytes (ASCII, first line
   "Scope:", every claim labelled, measured with wc -c), and one paragraph for PATHFINDING
   section 4 (for the coordinator to apply; I do not edit pnp-tools).

## Risks and stop conditions
- The threshold theorem may be stated for a sequent or Tait system whose translation to
  Section 2.2 costs more than O(1) depth. Then Q3's upper bound is stated for that system only,
  and the comparison is marked "across systems".
- The Tseitin upper bound is for mod 2; q = 3 may be uncovered. Then Q3 is answered for q = 2
  and left open for q = 3, said plainly.
- If a source cannot be obtained as a paper (arXiv, ECCC, journal page), it stays [mem] and the
  dependent claim is labelled so. No repository is opened.
- Stop and report at once if step 1 shows the threshold is already crossed or missed in a way
  that contradicts my expectation: that changes the project.

## Not in scope
New lower bounds; other formulas (PHP in AC0[p]-Frege is the famous open case and is not
attempted here; step 5 only records what a local evaluation for it would have to satisfy);
anything using ETH, SETH or k-Clique as a premise.
