# Side project 314: card 6be784f8be1c in Lean at k = 7 and k = 8 (assigned by coordinator message)

Written 2026-12-15 00:10 (local). I posted nothing.

## Result (Lean 4.36, hub Mathlib; propext, Classical.choice, Quot.sound; no sorry, no native_decide)
- `SP314.vote_test_7` and `SP314.vote_test_8`: the statement of `SP300.vote_test` (k >= 11) with
  "k = 7" resp. "k = 8" in place of "11 <= k": for EVERY field K with 2^k elements there is lam != 0 such that
  the 3-of-4 trace vote test with h = 1, d = lam is invariant under x + 1 and v + lam, accepts at most a third
  of all pairs, and accepts more than half of the points of every line v = (a^2 + a) x.
- So with the 300 proof the vote test is in Lean for k = 7, 8 and every k >= 11. k = 9 and 10 are NOT done.

## How
- Gen.lean (97 lines): `main_of_kap` (any k >= 1: a ratio with kap <= -11 and 0 <= q + 30 + 9 kap gives the
  density and line bounds; this is the second half of SP300.main), `kap_map` (kap is invariant under ring
  isomorphisms), `exists_of_model` (fields of equal size are isomorphic, Mathlib's
  FiniteField.ringEquivOfCardEq).
- Model7.lean / Model8.lean (158 lines each, generated from one template; table from gen_model.py): the field
  as Option (Fin (2^k - 1)): multiplication adds exponents of a primitive root g, addition goes through the
  Zech table packed into one number. Field axioms: multiplicative ones from Fin; distributivity by
  construction; a + a = 0 and commutativity by kernel evaluation over all elements / pairs; associativity
  from the (2^k - 1)^2 instances (1 + g^b) + g^c = 1 + (g^b + g^c), by `decide +kernel`.
  No irreducibility proof is needed: the field axioms are checked directly.
- Final7.lean / Final8.lean (49 lines each): the character sum for one ratio by `decide +kernel`
  (k = 7: kap 7 1 = -14; k = 8: kap 8 g = -18), then the statement.
- Negative control: "kap 7 1 = -13" is rejected ("decide proved that the proposition is false").

## Measurements (one run each, /usr/bin/time -v under fate)
- handin/vote_test_7.lean: 1,419 lines, 64,559 bytes, one import (Mathlib); 12.72 s, peak RSS 8,373,628 kB.
- handin/vote_test_8.lean: 1,419 lines, 64,930 bytes; 53.99 s, peak RSS 15,818,060 kB.
- Both files contain the 300 modules Base, Vote, Count (1,129 lines, without the Weil file), then Gen,
  Model, Final. No #print, sorry, native_decide or watermark line.

## Limits
- k = 8 is heavy: 15.8 GB peak, from the 255^2 associativity check in one `decide`. If the hub checker
  has less memory, the check must be cut into pieces (per b, or 16 blocks); not done.
- k = 9 (511^2) and k = 10 (1023^2) would need that cutting first; by the scaling seen here (4x cases gave
  about 4.5x time and 2x memory from k = 7 to 8) one-piece checks would not fit. Not started.
- The ratio is found by gen_model.py with the stricter Lean window (kap <= -11), not the exact condition of
  the hand proof; for k = 7 that leaves 8 good exponents, for k = 8 it leaves 74.
- The statement has no fixed hub card; it is the 300 statement at one k.

## Added 00:55: block-cut checks, k = 9 and k = 10
gen_lean.py K POLY writes ModelB<K>.lean and FinalB<K>.lean: associativity in blocks of about 16k pairs
("forall b, b / B = i -> forall c, ..."), commutativity from n one-variable checks plus scaling.
All theorems: propext, Classical.choice, Quot.sound; no sorry, no native_decide. One run each.

| k | polynomial, ratio, kap | single file | lines | time | peak RSS |
|---|---|---|---|---|---|
| 8 | 0x11d, g, -18 | handin/vote_test_8_blocks.lean (theorem vote_test_8b) | 1,457 | 36.40 s | 8,609,752 kB |
| 9 | 0x211, g^3, -34 | handin/vote_test_9.lean | 1,517 | 2:46.10 | 9,477,460 kB |
| 10 | 0x409, 1, -58 | handin/vote_test_10.lean | 1,757 | 15:34.28 | 20,776,752 kB |

- With SP300.vote_test (k >= 11) and vote_test_7 this covers every k >= 7.
- k = 10 is heavy: 20.8 GB peak in one file, above the 18G cap asked for (fate did not stop the run). As
  modules: model 14:54.40 at 13,967,360 kB, final module 33.41 s at 16,481,504 kB. The final module's cost is
  the evaluation of kap (1,022 traces, each with powers up to 2^9 by repeated multiplication) in one
  `decide`; cutting that sum into blocks, or a faster power, would lower it. Not done.
- The limits listed above for the one-piece k = 8 file are replaced by this table; the old
  handin/vote_test_8.lean (15.8 GB) is kept only for comparison.

## Added 01:36: lighter k = 9 and k = 10 (these replace the two rows above)
gen_lean.py K POLY PAIRS TERMS: finer associativity blocks and kap evaluated term by term against a packed
sign table in blocks, then one cheap sum. Single files (check_axioms twins, one run each, under a watcher
that would have killed the compile above 16 GB; it never fired):

| k | generator arguments | lines | bytes | time | peak RSS |
|---|---|---|---|---|---|
| 9 | 9 0x211 4096 32 (64 + 16 blocks) | 1,857 | 84,710 | 2:29.18 | 7,633,688 kB |
| 10 | 10 0x409 2048 16 (512 + 64 blocks) | 4,289 | 197,984 | 15:12.52 | 10,949,184 kB |

Standard axioms for SP314.vote_test_9 and SP314.vote_test_10. The power function was not changed; the
blocks alone were enough. Time is unchanged (the work is the same), only memory fell.
Every k >= 7 is now covered: 7 (vote_test_7.lean), 8 (vote_test_8_blocks.lean), 9, 10, and k >= 11 (300).
