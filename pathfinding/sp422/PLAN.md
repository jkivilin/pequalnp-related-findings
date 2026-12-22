# SP422 PLAN (queue item 6): Lean for sp406 Theorem 2, the slice bounds

2026-12-22 15:30 UTC, Fable (AI model). A plan for an executor, per the research protocol (I plan
and review; an executor writes the Lean). Not started.

## Source and base
Mathematics: side-project406_workdir/NOTES.md, "Proof of Theorem 2" (lines 63-100), reviewed.
Base file: side-project409_workdir/lean/GlueLowerBound.lean (920 lines; Theorem 1). Reuse without
change: Circ (eval, size, exists_read_set), Inp, Inp.val, Inp.verts, card_verts_le, thr, the
table lemmas (P_pair, Q_triple, R_pair, R_triple, V_triple, ...), exists_separating_input,
andChain / andAll, and the Dag model with its exists_read_set. New file:
SliceBounds.lean importing or copying the base (the executor decides; no edits to the base).

## Definitions to add
  def PairCorrectFn (S) (F : (Inp n -> Bool) -> Bool) : Prop :=
    forall p, p.card = 2 -> (F (fun a => a.val p) = true <-> Disjoint p S)
  def TripleCorrectFn (S) (F) : Prop :=
    forall p, p.card = 3 -> (F (fun a => a.val p) = true <-> (p ∩ S).card <= 1)
so that CorrectFn S F <-> PairCorrectFn S F /\ TripleCorrectFn S F (state and prove; one line).

## Theorems to prove (Circ model; then the Dag versions by the same read-set lemma)
With k = S.card, and ceil(k/2) written (k + 1) / 2:
 A1 (La2 lower). 2 * k + 2 <= n, PairCorrectFn S c.eval  ==>  (k + 1) / 2 - 1 <= c.size.
 A2 (La2 upper). 1 <= k  ==>  exists c, PairCorrectFn S c.eval /\ c.size = (k + 1) / 2 - 1.
 B1 (Lb2 lower). 3 <= k, 10 * k <= n, TripleCorrectFn S c.eval  ==>  k - 1 <= c.size.
 B2 (Lb2 upper). 3 <= k  ==>  exists c, TripleCorrectFn S c.eval /\ c.size <= 4 * k - 7.
 C  (corollary, arithmetic only). From Theorem 1 (glue_size_exact) and A2, B2: for k >= 2 (or the
    range the statements allow) and n >= k^2, choose 2 - 1 minus the two upper bounds is at least
    choose k 2 - 5 * k; state it exactly as the Lean arithmetic gives it, do not strengthen.
Check small cases of every statement by hand before proving (k = 1, 2, 3; the hypotheses on n
are those of sp406 and may be weakened only if the proof gives it for free).

## Proof outlines (from sp406; the executor follows them, deviations are reported)
A1. Read set D with |D| <= size + 1 (exists_read_set), mentioning at most 2|D| vertices; if
    size <= ceil(k/2) - 2 then at most k - 1... (as in NOTES line 66-73): two fresh outside
    vertices w, w' exist; for each i in S the good pair {w, w'} against the bad pair {i, w}
    forces (exists_separating_input) an input of D not mentioning w, w' that is 1 on the good
    and 0 on the bad pair; by the table it is P_i or an R containing i. New lemma needed:
    the pair analogue of Inp.sep / Inp.eq_R_of_sep ("is P_i or R_{i,l}"). Each input covers
    at most 2 elements of S, so |D| >= ceil(k/2).
A2. AND of R_p over a perfect matching of S plus one P_i if k is odd (andAll over a list).
    The matching: sort S (Finset.sort) and pair consecutive elements.
B1. As NOTES lines 79-95: ordered pairs (i, k') of distinct elements of S, good triple
    {i, w, w'} against bad triple {i, k', w}; separating inputs are Q_k', R_{i,k'}, or V containing
    k' and avoiding i; then the counting argument of the NOTES (the corrected count; read
    NOTES-v1.md's error note first).
B2. Prefix and suffix ANDs of Q over an enumeration of S, then k - 1 ORs; Circ needs the
    straight-line form: build with a helper that appends gates and tracks wire indices, or
    prove B2 in the Dag model first (explicit gate table) and transfer. The executor picks
    the cheaper; report which.

## Rules
No sorry, no native_decide, standard axioms only (print axioms at the end). Compile from
~/sources/pequalnp/pequalnp-proofs/lean with
  fate run --mem 10G --name sp422 -- nice $HOME/.elan/bin/lake env lean FILE
one compile at a time. Name theorems exactly; do not restate a theorem in words more strongly
than its Lean statement. Report measured time, not estimates.

## Success, kill
Success: A1, A2, B1, B2 (and C) compile. Partial success is reported as such, theorem by
theorem. Kill: the Circ model makes B2 cost more than the rest together and the Dag version
is also blocked; then deliver A1, A2, B1 and state B2 as open.

## Note for B1 (found while writing this plan) [by hand]
sp406's text assumes "s <= k - 3" and derives s + 1 >= k. To conclude Lb2 >= k - 1 one must refute
s <= k - 2, and the same argument does it: at most k - 1 read inputs, at most 2k - 2 mentioned
vertices, fresh outside vertices exist (n >= 10k), and the count gives at least k read inputs.
So "k - 3" in the text is a slip in the hypothesis, not in the result. The Lean statement B1
is the place where this gets settled: prove k - 1 <= c.size as stated, and report if only
k - 2 comes out.
