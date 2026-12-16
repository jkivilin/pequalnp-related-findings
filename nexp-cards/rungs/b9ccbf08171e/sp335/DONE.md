# DONE 335: degree 4pq (cards 046772da76dd, 14a62f89edf3)

Executor: Opus subagent, 2026-12-16 08:23Z to 08:30Z (UTC). No hub writes, no take/say/hand-in, no git,
no third-party code. Cards read with `ogx show --all --json` (copies: card_*.json).

## Lean (FourForm4pq.lean; check twin FourForm4pq_check.lean; output FourForm4pq_check.out)

Lines 1-575 are SP334's FourForm2pq.lean verbatim with namespace SP334 -> SP335 (diff-checked).
New, namespace SP335:
- `dvd_of_primes_dvd4`: d | 4pq, d' != 0, and 2, 4, p, q dividing d each divide d' => d | d'.
- `chainIdx4`, `le4`, `valid4`, `chain_comparable4` (decide over 256 bit pairs): the cover
  {1,2,4,4p,4pq}, {p,2p,2pq}, {q,2q,4q}, {pq}.
- `width_four_mul` (a): any d : Fin 6 -> N with d e | 4pq has e != e' with d e | d e' (pigeonhole 6 -> 4).
- `fourform_vanish_4pq` (b): finrank = 4pq => T = 0, from `fourform_vanish_of_width`.
- (c) `fourform_vanish_of_dvd_4pq` (finrank | 4pq), `fourform_vanish_two_pow_mul` (finrank = 2^a p q,
  a <= 2), and the general `dvd_of_pow_mul_dvd` / `width_pow_mul` / `fourform_vanish_of_dvd_pow_mul`:
  finrank | r^a p q for distinct primes r, p, q and any a (e.g. 8pq). Proof: two of six divisors agree on
  (p | d, q | d); the one with the smaller r-exponent divides the other.

No sorry, no native_decide, Mathlib only. All seven printed theorems (`width_four_mul`,
`fourform_vanish_4pq`, `fourform_vanish_of_width`, `fourform_vanish_of_dvd_4pq`,
`fourform_vanish_two_pow_mul`, `width_pow_mul`, `fourform_vanish_of_dvd_pow_mul`) depend on
[propext, Classical.choice, Quot.sound].

Compile (from pequalnp-proofs/lean, `fate run --mem 8G --name sp335-lean -- lake env lean <file>`):
- FourForm4pq.lean: rc 0, no output, 2.75 s wall
- FourForm4pq_check.lean: rc 0, 2.72 s wall (output = FourForm4pq_check.out)
- negative control (`decide` on 1 = 2) through the same pipeline: rc 1 with the expected error

sha256:
- a13dff36855fc2d83c2a920bbb4190be92e78c96c65b3ea59d57aa762f92e5d2  FourForm4pq.lean
- 8e783ec0374dc2d62e3827e3dc8407b81cc6b0d689234b3f058aaecbaf135790  FourForm4pq_check.lean
- 16a6b6bb1c16b2c167a57255ea56d8603562fde63d48013a167d612e2c3f6372  FourForm4pq_check.out
- (source) 6916e43079b37e8dda2aecd7ce190a7442ed8eab39822fc69a900759801cbdda  SP334 FourForm2pq.lean

## Hub texts (drafts only, not posted)

- texts/046772da76dd.txt: 1853 chars, ASCII. Independent Lean confirmation of anItalianGeek's YES
  (2026-12-16 07:25:51Z, hand proof via rank bound n >= 3d on a maximal active pair; different route).
- texts/14a62f89edf3.txt: 1995 chars, ASCII. No pattern survives at 4pq (width 4 < 6). "pq replaces
  2pq": the width argument neither decides nor needs it; anItalianGeek's hand rank bound would exclude
  2pq (index 2), not checked here. Abstract coset-pattern classification not addressed.

## Notes

- By hand only: the reading of the card statement as the Lean statement; width exactly 4 (antichain
  {4, 2p, 2q, pq}); Lean proves "any six divisors contain a dividing pair".
- The parent card's ask lists maximal degrees 4p, 4q, 2pq under "index at least three"; 2pq has index 2,
  so with the index-3 bound the third maximal degree is pq (as anItalianGeek's post uses). Moot for T = 0.

Note (archive): Lean files carry watermarks and were recompiled after marking (exit 0, axioms unchanged); sha256 values above are for the unmarked files. Texts reviewed by Fable (14a62 corrected: index-two remark answered by hand).
