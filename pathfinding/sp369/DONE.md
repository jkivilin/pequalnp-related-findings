# SP369 done: negation-limited circuits, the whole curve

Start 2026-12-19 10:30:46 UTC, end 2026-12-19 10:33:10 UTC (PROGRESS.md; times from date). Planner and executor: Fable.
Bookkeeping on results we had; no new bound. No Lean (the hub has no Fischer inverter statement
for several bits; the plan said to stop and report in that case).

## Result (NOTES.md)
1. Quotes from Kardes arXiv 2612.00464 with file lines (Thm 1.2, 1.3, 5.2, Lemma 5.1, 2.1,
   Thm 3.2 proof, Cor. 6.4). Neither S1 nor S2 is in the paper's text (searched for growing
   D or c, "quasi", and any remark on the method's reach).
2. S1 [by hand]: for every width D, a monotone f of size s has a circuit with
   ceil(log2(ceil(n/D))) NOT gates and size at most
   ceil(n/D)(n+1)^D(2s + 4n^2 + 2nD + 6) + poly(n). Contrapositive: the size threshold at
   width D. One-way for growing D; equivalence only for constant D. Quasi-polynomial threshold
   at log n - log log n + O(1) NOT gates.
3. S2 [by hand; computed check]: the subcube-fibre ceiling of 348 is at most (D+1)2^(D+1) at
   that number of NOT gates and is below the threshold for every n and D. The ratio, about
   (n/2)^D, is the thin-interpolation gap.
4. Known lower bounds on the same axis: 2^(Omega(sqrt D / log D)) at about log(n/D) NOT gates
   [by hand from Lemma 2.1 and Thm 3.2 with the seed size free].
5. Corrected PATHFINDING 5e paragraph: NOTES.md section 6.

## Files
PLAN.md, PROGRESS.md, NOTES.md, DONE.md, texts/note.txt (1,873 bytes, ASCII),
tools/curve.py (self-contained, python3 -I, ALL OK), tools/curve.out. No web access.

## Limits
- S1 relies on Kardes's proof of Thm 5.2 read with D free, and on her citation of Fischer's
  inverter ("polynomial size", not made explicit). The band constant is 358's Lean one.
- S2 inherits 348 section 6a, which is by hand and was reviewed once.
- The lower-bound shape in item 4 inherits the unrefereed monotone seed bound of the paper.
- The paper search was a text search of our copy (v1).

## Candidate experiments on thin interpolation at D = 2 (asked for; not a promise to run)
What 348 and 358 found: at n = 4..6 the exact monotone size of a two-layer band never exceeds
its dearer slice, because the weight thresholds dominate everything at these sizes. Any new
experiment has to remove that effect or it will be uninformative again.
E1. Thresholds for free. Give the SAT search all functions Thr_j(x) and Thr_j(x without x_i)
    as free inputs, and compare, for every monotone f on n = 5 (all 7581 of them is too many
    exactly; a sample plus the structured ones) and a sample at n = 6: C*(f) = general size,
    S*(f, a) = monotone size of the slice, B*(f, a) = monotone size of the two-layer band,
    all with free thresholds. Then S* should be close to C (Berkowitz without his overhead),
    and the quantity of interest is max B*/C*. Reading: bounded ratio at n = 5, 6 says little;
    a ratio that grows from n = 4 to 6 on a recognizable family would give a candidate for a
    lower-bound proof. This is the one I would run first. Tool: probe/monoexact.py of 348
    with extra input wires; about a day of machine time at n = 6 by the 348 timings.
E2. All-deletions with free thresholds: the same for AD* (all n values f(x - e_i) on one
    slice). 358 found AD/C <= 7/3 at n = 4, 5 without free thresholds. Same reading as E1.
E3. A formula version: monotone formula size of a two-layer band against the slices, with the
    Karchmer-Kushilevitz-Nisan LP lower bound, n <= 6. Gives certified lower bounds, but for
    formulas, and LP bounds are at most quadratic: cannot show a superpolynomial gap.
E4. Not computational: the dense-negatives family of 348 section 7, item 3 (complete
    (k-1)-partite graphs against k-cliques inside a two-layer window), by hand.
None of these can decide the asymptotic question; E1 can only suggest where to look.

## No further route: what would have to change for each to reopen
- Decoders / local evaluations (360-368): a local evaluation that is not of shift type, for a
  formula not known to have polynomial Frege proofs; or any bound whose dependence on depth
  beats D^(O(1)/d). Without one of these the line stays below the Frege threshold (366).
- Negation-limited circuits (348, 358, 369): a decision on thin interpolation, even at D = 2
  (a monotone band circuit of size 2^(O(D)) poly, or a band lower bound above the slices'
  cost); or a lower-bound argument outside the subcube-fibre class that reaches near
  log n - log log n NOT gates.
- Meta-complexity (353-356): a statement that is not an equivalence between two open
  statements, e.g. an unconditional lower bound for MINnKT-type problems in a restricted
  model together with a magnification theorem for that model.
- Explicit bounds for general circuits (346, 357, 359): an independent check of the imported
  volume bound (49); its source is a manuscript in a repository that we have not opened and
  that needs the user's yes. With (49) verified, the question becomes whether the volume
  method applies to an NP function that is not in AC0.
- Hardness magnification (346): a lower-bound technique that provably fails in the presence
  of small fan-in oracle gates, applied to any problem on a magnification frontier; or a full
  reading of Atserias-Mueller's uniform theorem to see what its hypothesis needs.
- Algebraic route: any implication from VP != VNP toward Boolean lower bounds; none is known.
- Proof complexity beyond AC0[p]-Frege: any lower-bound method for a system with unbounded
  depth (Frege itself); nothing is known and I have no idea to test.
I see no checkable next step on any of these today. I would rather stop than invent one.
