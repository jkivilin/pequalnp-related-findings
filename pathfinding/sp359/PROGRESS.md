# Side project 359: plan stage. 2026-12-18 14:25 PLAN.md written by Fable.
2026-12-18 12:25Z (14:25 local): executor (Opus) started. Read PLAN.md, 357 NOTES/DONE/REVIEW, paper Sec. 7.3, hub Defs.
Board search (network, volume, distinct): no related task. Library grep: no TensorNetwork/BitNetwork/trivalent/
hyperedge definitions (hits are unrelated: TrivalentTree section in a pcx file, hyperedge in NewLowMerge).
Reusable: MetaComplexity/Helpers/Shannon.lean (wiresFrom lemmas, shannon: every f has a circuit, <= 5*2^k gates).
Design: Net K E (W internal wires as Fin W, vertex list), generic `extend` op (value + count lemmas), circuit
network built gate by gate with an open leg per wire (closers at inputs, eq vertex per consumption).
2026-12-18 ~12:50Z: Network.lean compiles without errors: D1-D2 (Vtx, Net, WF, Trivalent, value, volume), generic
`extend` with value/count lemmas, gadget ops, circuit network `circNet`, T1 `lemma_7_15` (any CommSemiring,
gates reading <= 2 wires, any GateOp): volume <= 9*size + 2*n + 4. Next: D3/D4 (Represents, VolLE), T2, sanity
checks, non-vacuity; then Distinct.lean.
2026-12-18 13:05Z: Distinct.lean compiles: D5-D7, layout independence (VolLE invariant under input permutations,
so Hyp49 is the same statement in every bit layout), T3 padding (same size), T4 main / main_of_lin /
main_all_lengths / main_quant. #print axioms: standard three only. Sanity #evals (lean/Sanity.lean) all match.
Next: T5 Parity.lean (both directions), then logs, sha256, NOTES, DONE, note.txt.
2026-12-18 13:09Z: Parity.lean (T5, both directions) compiles. Added VolLE.card_le / volLE_D_ge / D_one_not_const
(non-vacuity), hyp49At_iff_floor (plan's floor form), single-file SP359All.lean. Clean rebuild with nice via fate:
all exit 0, no warnings; 30 #print axioms lines, all [propext, Classical.choice, Quot.sound]. sha256 in
logs/sha256.txt. NOTES.md, texts/note.txt (1508 bytes, ASCII) written. Next: DONE.md, end time.
2026-12-18T13:10:00Z: DONE.md written; all deliverables in place. End of executor run (start 2026-12-18T12:25:30Z).
- 2026-12-18 15:11 Fable review: REVIEW.md; note unchanged.
