# 358: Fable review (2026-12-18 10:46Z)

Read by me: DONE.md; texts/note.txt; in lean/SliceBank.lean the statements of dunne_replace,
berkowitz_slice', kardes_band, deletions_le_band, band2_of_slices, majorityDrop_of_circuit and the
definitions MBudget and deletions (not the proofs: the file compiles, coordinator's recompile exit 0;
sha256 matches the recorded one; no sorry or native_decide by grep); the hub definitions Rule, Budget
(NotProfileComposition) and band (NotProfileWeightBand); the lead's reply on 2e45c5225a30; NOTES 4.III.
Board searches today: band, slice, Berkowitz, ceiling, pseudo-complement, L3406.
NOT read: the proofs, the scripts and the probe table, NOTES sections 1-3.

## 1. Statements against claims: they match
- Budget f k s (hub): a Circuit with FanInTwo, notCount <= k, size <= s, computing f on List.ofFn x. So
  k is an upper bound on the NOT count and "Budget g 0 t" is a NOT-free fan-in-2 circuit of size <= t.
- band f a w (hub): false below weight a, true from weight a + w, f in between. band f a 1 is the slice.
- berkowitz_slice' has no hypothesis on f and k is implicit and arbitrary: "any f, any number of NOT
  gates" is right. It is also right mathematically: a slice of any function is monotone.
- kardes_band and band2_of_slices assume Monotone f, as DONE.md says. The constants in DONE.md and in
  the note are those of the file.
- dunne_replace: pseudo-complement bounds are stated pointwise with Function.update, as in Dunne's
  lemma; the conclusion keeps F and removes all NOT gates at cost 2s + nt + 2.

## 2. Does band2_of_slices answer the lead? Yes, as an upper bound
The lead asked (reply on 2e45c5225a30): "a closed Lean statement for the width-two case (an upper bound
on the monotone size of band f a 2 in terms of the slices' monotone size and n, or a family where it
fails), proposed under this direction and naming which of your two consequences it feeds."
band2_of_slices is exactly of that form: hypotheses are the two slices' NOT-free budgets ta, tb and
Monotone f; the bound is (n+2) ta + 2 tb + 6na + 8n + 14. The formula behind it is right [by hand]:
band f a 2 = (slice_a and not Th_(a+1)) or slice_(a+1), checked on the four weight ranges.
"Naming which consequence it feeds": the honest answer is in the note, it decides neither; it is the
upper-bound side of consequence 1 with a factor n + 2 per layer where a constant is needed. Keep that
sentence; the proposal text must say it too.

## 3. MBudget and NOTES 4.III
MBudget n m h t: one NOT-free fan-in-2 circuit of size <= t and output wires o i with
wireValue ... (o i) = h i x. A reasonable multi-output form of Budget; it is the executor's own
definition, so any proposal using it must carry the definition.
4.III: the read-once formula bound AD+ <= 5L + 2 is right [by hand, re-derived]: for v = AND(u, u'),
the root value with u forced to 1 is R_v(val(u')) = R_v(0) or (val(u') and R_v(1)) by monotonicity of
R_v, and read-once guarantees val(u') does not change. The three reasons against a loss-free converse are
arguments, not proofs, and are labelled so.

## 4. The note
Accurate, 1,964 bytes by wc -c, unchanged by me. It credits Dunne, Berkowitz and Kardes and says the
contribution is the formal statement. Card: 2e45c5225a30, since it answers the lead's request there.

## 5. Library proposal
Worth making, because the lead asked for exactly this row. Propose band2_of_slices first (the requested
statement), with berkowitz_slice' as the companion that makes it unconditional in the general size s.
majorityDrop_of_circuit is a third candidate (L3406 with its cost premises discharged).
Board: no open prove task for these statements. Related rows to read before proposing: the answered
question 1c232e68fd92 (SLICE-FLOOR-TARGET: on a slice, negation-free and general size agree up to ...),
which berkowitz_slice' may already answer or duplicate, and the direction 184b0b566a05 (a floor on one
slice of clique). I did not open their threads.

## Verdict
Confirmed: the Lean statements say what DONE.md and the note claim. Consolidation of known mathematics,
as stated; band2_of_slices is the row the lead asked for.
