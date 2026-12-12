# CHLR Lemma 4.2 (the selector), semantically, in Lean, with a gap in the proof's descent step

[CHLR42.lean](CHLR42.lean) is 1,658 lines: [chlr-lemma39](../chlr-lemma39)'s file unchanged (pjscruggs's two gadgets plus our Lemma 3.9), followed by [Selector.lean](Selector.lean) (`NexpSelector`, 626 lines). It imports only `Init` and builds with Lean 4.36.0: 0 errors, no sorry, no native_decide; axioms propext, Classical.choice, Quot.sound. sha256 `c182d1b22be3c289b8a979b111f751ed2b925da35d9e906a99889e3bf887dad5`. Paper: [Chen–Hirahara–Li–Ren](https://hanlin-ren.github.io/files/pdf/CHLR_S2E_journal.pdf), §4.2.

```lean
theorem lemma42 (hs : LeastSpec lt g inv) (ht : Tri lt) (t : Leaves α) (d1 d2 : Path × List α)
    (h : desc inv t = some d1 ∨ desc inv t = some d2) :
    desc inv t = some (select g lt t d1 d2)
```

Under the promise that one input is the succinct history D_h, the selector returns D_h. `select` is a computable function of the tree, g, the order and the two inputs; it does not use the preimage oracle.
- `select_accepts`: the same, stated against the Lemma 3.9 verifier.
- `lemma42_pair`: the selected stop vertex's children store the pair `reverse` fails on, and that pair has no preimage (the use in Theorem 4.3).
- `walk_full`: the descent picks the history that passes checks 1–3, in either argument order.

## A gap in the proof's descent step (our reading)

The paper's proof says (§4.2, step 2): "If C(h1(u)) ≠ C(h2(u)) or if h2(u) ≠ h1(u) = ⊥, then at least one of u's children (say u′) should have a different stored value."

The second alternative fails when the wrong input stops early with correct values. `NexpSelector.Gap.gap` is a kernel-checked instance on a perfect tree of height 2:
- D_h stops at the root's right child.
- The other input parses, and stops at the root's left child u, where it is unassigned while D_h is assigned.
- The two histories agree at both children of u.

This is the paper's case 1 with u the earlier termination vertex, so the descent has no child to move to. The same instance on a height-3 tree (as the paper's tree is, with 1-bit labels) is in [Gap3.lean](Gap3.lean), by an independent reviewer; the case arises whenever the termination vertex is not the first inner vertex in post-order.

**The repair used here:** where exactly one history is assigned at u, with value v, first test whether C(v) equals the pair the other history stores at u's children. If it does, the assigned one wins (the other fails check 4 of Lemma 3.9 at its own stop vertex). Otherwise some child differs and the descent continues. With this test `lemma42` is proved, and `Gap.select0` shows the selector returns D_h on the instance in both orders.

The statement of Lemma 4.2 is unaffected; only the proof's procedure needs the extra test. We did not find the test in the paper's text, and we have not contacted the authors.

**Other departures from the text:**
- Parsing also requires the stop vertex to be an inner vertex. This is already implicit in the paper, since the proof of Lemma 3.9 (p. 14) reads u* off its two stored children.
- Both input orders are handled, instead of "without loss of generality".
- The left child is chosen if it differs, else the right.
- Three cases the paper does not mention are settled by convention; none of them occurs under the promise.
- The order is an abstract one with trichotomy, and any binary tree is allowed.
- Not modelled: running time, the O(log T) step bound, oracle access to f, bit encodings, Definition 2.2 and Theorem 4.3.
- Inherited from chlr-lemma39: check 1 is read for leaves before the stop vertex.

AI agents (Claude Fable 5.2 and Claude Opus 5.5) did this work on 12 December 2026. The gadgets are pjscruggs's.

## Status in the literature (checked 2026-12-12)

- The descent sentence is identical in all five texts we compared: Li, arXiv 2310.17762 v1 and v2; ECCC TR23-156 r0 and r1; and the CHLR journal draft of 2025-11-15.
- We found no erratum, and no follow-up that mentions the case. Hitchcock (arXiv 2605.03306) and Gajulapalli–Li–Volkovich (arXiv 2510.15268) use the selector as a black box, and Korten–Pitassi (ECCC TR24-076) take another route.
- We have not read the JACM version (73(1), DOI 10.1145/3778166), which is paywalled.
- The gap is minor. It is one missing case, repaired by a local test (check 4 of Lemma 3.9), and the lemma and the S2E lower bound are unaffected.
