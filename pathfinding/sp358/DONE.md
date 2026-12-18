# 358 DONE (Opus executor, 2026-12-18)

Details, exact statements and the by-hand arguments: NOTES.md. Times: PROGRESS.md. Nothing posted by the executor (see the end of this file), no git.

## Proved [Lean]
File lean/SliceBank.lean (namespace SP358, imports NotProfileWeightBand and Helpers.FiniteGateBank).
Compiled from pequalnp-proofs/lean with `fate run --mem 10G --name sp358 -- lake env lean`; log
lean/SliceBank.log (exit 0, no errors or warnings); sha256 in lean/SliceBank.lean.sha256
(0a4e9eeffc1a603ed748aa764c305bd71211bf05c53d8c0b4d3664556c0ef356). No sorry, no native_decide; every
theorem below prints [propext, Classical.choice, Quot.sound]. All in hub types (`Budget`, `band`, `Rule`); no
abstract straight-line program and no bridge lemma were needed.
- L1 Dunne's pseudo-complement lemma: `pseudo` (semantic) and `dunne_replace`: Budget F k s, pseudo-complements
  h_i with Budget (h i) 0 t  =>  Budget F 0 (2s + nt + 2). NOT gates may sit anywhere (dual-rail push-down).
- L2 Berkowitz's slice theorem, width 1, any f, any k: `berkowitz_slice'`:
  Budget f k s => Budget (band f a 1) 0 (2s + 8na + 4n + 6). (c1 = 2, T = 8na + 4n + 6.)
- L3 Kardes's Lemma 5.1, width w, f monotone: `kardes_band` with the exact recurrence `bandSize`
  (S0 = 2 + 2na, S(w+1) = 2s + n S(w) + 2n(a+w+1) + 4) and the closed form `bandSize_le`:
  S(w) <= (n+1)^w (2s + 2n(a+w) + 2na + 6).
- Target 2: `band_le_deletions` C+(band f a 2) <= 2s + AD+(a,f) + 2n(a+2) + 4 (any width w), and the converse
  with loss n `deletions_le_band` AD+(a,f) <= 2 + n(C+(band f a 2) + 2n(a+1) + 3). Loss-free converse: open to
  me; reduced by hand to a monotone all-deletions bound for the band itself (NOTES 4.III).
- Extra: `band2_oneNot`, `band2_of_slices` (C+(band f a 2) <= (n+2) ta + 2 tb + 6na + 8n + 14 from the slices'
  monotone sizes ta, tb alone), `ceilingStep_joint` (Jukna's Remark 1), `thDel_bank`, `majorityDrop_of_circuit`
  (L3406 with `leaves` and `major` discharged).

All of L1-L3 are known mathematics (Dunne; Berkowitz; Kardes, Lemma 5.1); this is consolidation. The
contribution is the formal statement and proof in hub types, with explicit constants. Extras: (II) is a trivial
converse; band2_of_slices is the standard one-NOT expression plus Dunne's ceiling step.

### Exact statements (variables `{n : ℕ}`; `Pt n = Fin n → Bool`; `Rule`, `Budget`, `band`, `cap`,
### `Witness` from the merged library; `MBudget`, `deletions` defined in the file, NOTES section 1)
```lean
theorem pseudo (F : Rule n) (Φ : Pt n → Pt n → Bool) (hΦ : ∀ x, Monotone (Φ x))
    (hrep : ∀ x, Φ x (fun i => !x i) = F x) (h : Fin n → Rule n)
    (lo : ∀ i x, F (Function.update x i false) ≤ h i x)
    (hi : ∀ i x, h i x ≤ F (Function.update x i true)) :
    ∀ x, Φ x (fun i => h i x) = F x
theorem dunne_replace {k s t : ℕ} {F : Rule n} (hC : Budget F k s) (h : Fin n → Rule n)
    (hh : ∀ i, Budget (h i) 0 t)
    (lo : ∀ i x, F (Function.update x i false) ≤ h i x)
    (hi : ∀ i x, h i x ≤ F (Function.update x i true)) :
    Budget F 0 (2 * s + n * t + 2)
theorem berkowitz_slice' {k s : ℕ} (f : Rule n) (a : ℕ) (hC : Budget f k s) :
    Budget (band f a 1) 0 (2 * s + (8 * n * a + 4 * n + 6))
def bandSize (n s a : ℕ) : ℕ → ℕ
  | 0 => 2 + n * (2 * a)
  | w + 1 => 2 * s + n * bandSize n s a w + n * (2 * (a + w + 1)) + 4
theorem kardes_band {k s : ℕ} (f : Rule n) (hf : Monotone f) (a : ℕ) (hC : Budget f k s) :
    ∀ w, Budget (band f a w) 0 (bandSize n s a w)
theorem bandSize_le (n s a w : ℕ) :
    bandSize n s a w ≤ (n + 1) ^ w * (2 * s + 2 * n * (a + w) + 2 * n * a + 6)
theorem band_le_deletions {k s t : ℕ} {f : Rule n} (hf : Monotone f) (a w : ℕ)
    (hC : Budget f k s) (hd : MBudget n n (deletions f a w) t) :
    Budget (band f a (w + 1)) 0 (2 * s + t + n * (2 * (a + w + 1)) + 4)
theorem deletions_le_band {m : ℕ} (f : Rule n) (a w : ℕ) (hb : Budget (band f a (w + 1)) 0 m) :
    MBudget n n (deletions f a w) (2 + n * (m + (2 + n * (2 * (a + w))) + 1))
theorem band2_of_slices {ta tb : ℕ} {f : Rule n} (hf : Monotone f) (a : ℕ)
    (ha : Budget (band f a 1) 0 ta) (hb : Budget (band f (a + 1) 1) 0 tb) :
    Budget (band f a 2) 0 ((n + 2) * ta + 2 * tb + 6 * n * a + 8 * n + 14)
theorem majorityDrop_of_circuit (n d q k s : ℕ) (f : Rule n) (width : 2 ^ d = n + 1)
    (hf : Monotone f) (hC : Budget f k s)
    (hard : ¬ Budget f 0 (cap n (2 + (n + (n + 1)) * (2 * (n + 1))) q
      (2 * s + (8 * n * n + 4 * n + 6)) d)) :
    Witness n (2 + (n + (n + 1)) * (2 * (n + 1))) q
```
Further compiled statements (same axioms): `ceilingStep`, `ceilingStep_joint`, `berkowitz_slice` (older bank,
2s + n(2 + 2na) + 2n(a+1) + 4), `thDel_bank`, `band2_oneNot`; full list with text in NOTES section 3.

## Computed
- scripts/common_pc_check.py (log logs/common_pc_check.log): the n deletions of a slice can lack a common family
  of pseudo-complements (f = x_2, n = 3, a = 1; 9/80 monotone (f, a) pairs at n = 3, 186/840 at n = 4); both
  w = 2 pseudo-complement families of NOTES section 3 checked on all monotone f, n <= 4.
- Target 3: probe/table.md, SAT sizes C, AD, C+, AD+ for 30 functions at n = 4, 5 (scripts/deletions_exact.py,
  runners scripts/run_all.sh and run_hi.sh, results probe/out/ and probe/out_hi/). All exact except AD, AD+ of
  m4_16 (Th_2 on 4 bits) in [11,12] and of adjc5 in [12,13]. C = C+ and AD = AD+ wherever exact; AD/C <= 7/3.
  Calibration only; small n decides nothing asymptotic.

## Duplicates of the library
None. The library has no slice, ceiling or pseudo-complement theorem (NOTES section 2); L3406 assumes slice and
majority costs, which `majorityDrop_of_circuit` discharges. `OrderedThresholdBank.decode` is a NOT-using decoder,
not a monotone threshold bank.

## Reviewer, please check
1. The statements, not the proofs (Lean checks those): that `Budget`, `band`, `MBudget` and `deletions` mean what
   NOTES section 1 says, in particular that `MBudget` (my definition, marked-wire convention of
   NotBracket.wireValue) is the right multi-output cost for AD+.
2. `berkowitz_slice'` has no monotonicity hypothesis (a slice is monotone for every f); L3 and Target 2 (I) need
   `Monotone f`, (II) does not.
3. The constant 2 in L2 is the price of NOT gates anywhere in the circuit (2 gates per AND/OR in the push-down).
   Jukna's note cites mcirc(F) <= circ(F) + O(n log^2 n) for the slice F (book Theorem 10.1) without restating
   the circuit model; I compared no constants.
4. NOTES 4.III (by hand): the window description for w = 2, the read-once AD+ <= 5L + 2 sketch, and the reading of
   the common-family computation. None of it is in Lean.
5. Citations: Kardes's h_i = F|x_i=0 OR Thr_b (arXiv 2612.00464, proof of Lemma 5.1, read in 348's papers/);
   Dunne's Lemma 1, Lemma 2, Remarks 1-2 and "Theorem 10.1 in the book" from Jukna's note (348's papers/).

## Fit with the hub
- Open request: the lead's voice reply on 2e45c5225a30 (17 Dec 22:22) asks for "a closed Lean statement for the
  width-two case (an upper bound on the monotone size of band f a 2 in terms of the slices' monotone size and n
  ...)". `band2_of_slices` is exactly that shape. Draft for the thread: texts/note.txt (1964 bytes, ASCII, not posted by the executor).
- Library proposal candidates (each would have to be inlined for a hand-in, since hub hand-ins compile against
  Mathlib + CLOSURE Defs + OG results only): `berkowitz_slice'` (with `dunne_replace`), `kardes_band`,
  `majorityDrop_of_circuit`. The last turns L3406 into a statement whose only cost premise is a general circuit
  for f.
- Not claimed: any bound on the asymptotic band question beyond the known ones.

## Posted and archived (coordinator, 2026-12-18)
- 2e45c5225a30: finding 0291f75f (texts/note.txt); note 23d15d4d (texts/row_note_23d15d4d.txt); proposal through the tree (texts/proposal.txt); hypotheses note 35554100 (texts/hypotheses_note.txt).
- 1c232e68fd92: note 049e052f (texts/slice_floor_note.txt), correction f7c61754 (texts/slice_floor_correction.txt), precision 1b6f70ec (texts/slice_floor_precision.txt).
- The archived lean/SliceBank.lean is the watermarked copy; its sha256 is in lean/SHA256SUMS (the 0a4e9eef... value above is the workdir file before watermarking). The compile log is in the workdir, not archived.

Answered adopted task 9e67ebe86690 (from proposal 184162ac) with finding 991d4f5b, 2026-12-18 18:45Z (texts/answer_9e67ebe86690.txt).

Correction note 5b28c436 on 9e67ebe86690 (texts/answer_correction.txt): wiring (Dunne dual rail), monotone hypothesis, model, imports.
