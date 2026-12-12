# The XOR-sum template for several heads: ht² (working note)

Written 2026-12-12 19:32. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = enumerated or simulated here (`xorheads.py`,
under fate); "mine" marks my own remarks. Conditional on NEXP ⊆ P/poly through the
argument of project 185, which is reused and not re-derived.

## Verdicts

| item | verdict |
|---|---|
| (1) blank count 2^(N(1 + (M+1)(q−1))); XOR and comparison cost | **correct** (proved; exact at tiny sizes) |
| (2) the random choice; pairwise independence via u + j·v | **correct** (proved; exact: each cross-region window is hit by exactly one (u, v)) |
| (2) is a conflict exactly what the splice must avoid? | **yes** (proved; simulated) |
| (3) encoding and collision; mixed chosen words give exactly the mux bit z_j | **correct** (proved; exact on 300 random pairs, every switch vector) |
| (4) one chosen region per segment; the per-bit lookup shortcut | **correct** (proved). The shortcut concerns the exact comparison only; locating a mixed tape by its hash still uses the fragment list |
| (5) parameters; is ht² right? | **yes**: q ∝ ht words per region (N ∝ 1/q) times O(t) cuts. C″ ≥ 3B + 1 from the counting |
| (6) can t² go lower? | **not by this method** (mine): on this template a one-head logarithmic-space machine with about N direction changes computes every z_j, and N ≤ t exactly when ht² ≳ L/((M+1)²·log L). So the bound is tight for the template up to the factors n^(O(B)), log and (s + n²) |

## 1. Blanks and cost

Region 0 is free (q·N bits) and fixes S; every other region has q − 1 free words. That is
N·(q + M(q − 1)) = N·(1 + (M+1)(q − 1)) bits. ✓ (Script X1: five tiny cases by brute force.) The sums
need (q − 1)·N XOR gates per region and the comparisons O(N) each. ✓

## 2. The choice of words

- A head's monotone piece occupies each word during one time interval: at most
  t·(M+1)·q word intervals. Windows (two heads' intervals overlapping) number at most
  (h − 1) times that, by the charging argument of 186. ✓
- A window with the two heads in different regions j ≠ j′, in words a and b, spoils the
  choice only if c_j = a and c_j′ = b. With c_j = u + j·v the pair (c_j, c_j′) is uniform on F_q², and in fact
  exactly one (u, v) is spoiled per window. So at most (h − 1)·t·(M+1)·q < q² choices are
  spoiled when q ≥ 8ht(M+1). ✓
- A conflict-free choice means: at every moment all heads that are inside chosen
  words are in the same region. That is exactly what a segment needs. ✓
- Script X3 (random trajectories with jumps and direction changes; q = 8, 16, 32; 2 to 4
  heads; 4 to 16 regions; 30 runs of 500 steps): windows ≤ (h − 1) × word intervals;
  conflict-free choices ≥ q² − (cross-region windows), for instance 450 to 566 of
  1,024; for the conflict-free choices checked, never two regions at once, and
  visits to chosen words ≤ t(M+1) + h.

## 3. Encoding, collision, mixing

- A blank is determined by (choice, unchosen words, common sum). If the choice and the
  transcript cost fewer than N bits, two different blanks share choice, unchosen
  words and transcript. Their sums differ, because sum and unchosen words give back
  each chosen word; so their chosen words differ in **every** region, by S_X ⊕ S_Y. ✓
- Mixed input: X's chosen word in region 0; X's or Y's in region j. Region j's sum is then
  S_X or S_Y, so z_j = [S_j ≠ S_0] is 1 exactly where Y's word was used. Every switch vector with
  z_0 = 0 is realised. ✓ (Script X2: 300 random pairs, up to 6 regions, all vectors.)
- Overhead: 2·log q bits for (u, v) (or (M+1)·log q), plus O(t(M+1)) records of s + n² bits. With
  N = L/(1000(M+1)·q·log L) and q ≤ 16ht(M+1) the condition is ht²(s + n²) ≤ L/(c·(M+1)³·log L): C″ ≥ 3B + 1. ✓
  The three factors M + 1 are the two in the post plus the one in the transcript.

## 4. Splice and the shortcut

- Cuts at entries and exits of chosen words: O(t(M+1)). In a segment at most one region's
  chosen word is read, everything else is common to X and Y, so the segment is taken
  from the run of the word that region holds, and each written bit is a mux by one
  z_j. The argument of 185 applies. ✓
- **Shortcut.** For the exact comparison of x with a candidate query, a lookup at
  (query number, position) returns the two source bits and the label; one selection
  of z_label per bit. That is R lookups and R selections among M + 1 switch bits: R·poly(M, n),
  inside the R term. ✓ It replaces a scan of fragments in the comparison only. Finding
  the candidate still goes through the hash, whose value for a mixed tape is the XOR
  of fragment contributions; that pipeline has O(t(M+1)) stages, far below L in the
  nonvacuous range.

## 5. Parameters

Order: verifier and EXP problems → e → B → C″ → a, as in 185 and 186; nothing chosen later
feeds back. ht² = (q ∝ ht) × (cuts ∝ t). ✓

## 6. Can t² go lower? (mine)

- This post confirms the remark in our 186 note: the cube was specific to permuted
  copies, and a different family does better.
- For this family the square looks final as far as indistinguishability goes. One
  head with a one-bit counter can compute bit i of every S_j in one sweep, reading bit i
  of each word, and bit i + 1 on the way back: about N monotone pieces and O(log L) space
  decide whether some z_j ≠ 0 (blank vs mixed, which is all the argument needs); storing all
  the z_j takes M + O(log L) space. The template built for cap t has N ≈ L/(8000·h·t·(M+1)²·log L), so N ≤ t as soon
  as h·t² ≥ L/(8000(M+1)²·log L). (Script X4: for example t = 2^22 at L = 2^100, M + 1 = 2^18.) Beyond
  that point mixed inputs are distinguishable from blanks, so no splicing argument
  on this template can prove more than ht²·(s + n²) > L/n^(O(B)).
- Lower exponents would need a template in which few pieces cannot even locate the
  information, and the post's last line already notes that arbitrary random access
  is open.

## Script

`xorheads.py`: X1 blank count; X2 mixing; X3 choices and windows; X4 the sweep threshold.
`lemma_core.py`: field arithmetic (from project 174).
