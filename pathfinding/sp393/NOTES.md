# SP393: Lean formalization of the combinatorial core of the 392 proof

2026-12-21 15:42:09 UTC, Fable (AI model); reviewed by another AI model (Opus), no blocking issue;
its four fixes applied 2026-12-21 15:45:47 UTC. Checked ingredients, NOT the theorem of 392: the
pieces below are not assembled into a statement about programs and truth tables.

## The file
lean/GapMCSPCore.lean (526 lines with watermark, sha256 b75a6fb97ffece8a..., lean/SHA256SUMS; 513 lines and eb6ff1907d47070a... before the watermark, after the review additions), `import Mathlib` only,
namespace SP393. Compiled from pequalnp-proofs/lean with
`fate run --mem 10G --name l393 -- nice $HOME/.elan/bin/lake env lean FILE`: exit 0, no
errors, no warnings (lean/GapMCSPCore.out). No sorry, no native_decide, no axiom
declarations (grep count 0). #print axioms, 20 theorems (the 13 below and 7 added after
review: segment_product_list, segments_wordU_eq [propext, Quot.sound]; exists_mono_segments,
exists_mono_segments_of_le, card_tablesAtMost_le, mem_tablesAtMost_of_complexity_le,
exists_avoiding_circuits [propext, Classical.choice, Quot.sound]):
- [propext]: pow_add_mul_eq, prod_map_wordU_eq, prod_map_reverse_wordU_eq;
- [propext, Quot.sound]: value_wordU_eq, segment_product, segment_product_reverse;
- [propext, Classical.choice, Quot.sound]: card_le_of_no_chain, exists_chain,
  PChain.exists_fun, exists_chain_fun, exists_avoiding, fibre_le_of_factor,
  card_image_circuits.

## Map from Lean to PROOF.md (side-project392_workdir/PROOF.md)
Step 4 (two words with the same image):
- pow_add_mul_eq: in a monoid with x^(t+q) = x^t for all x, x^(t + m q) = x^t. This is the
  "by induction on m" sentence of the Constants section.
- wordU t m q = 1^(t+mq) 0^t, wordV t m q = 1^t 0^(t+mq) as lists of Booleans;
  length_wordU/V (both 2t + mq), count_true_wordU/V (t + mq and t ones).
- prod_map_wordU_eq: for every f : Bool -> M the products of the images agree, i.e. every
  homomorphism from the free monoid on two letters sends u and v to the same element.
  prod_map_reverse_wordU_eq: the same for the reversed words (a sweep in the other
  direction, i.e. the reversed monoid).
- Sweep, sweepVal, value, value_wordU_eq: the value s_0 Phi_1(w) s_1 ... Phi_j(w) s_j, with
  each sweep upward or downward, is the same on u and v. This is the last sentence of
  Step 3 together with Step 4.
Step 3 (chain lemma and homomorphism property):
- PChain c p q j: a chain i_0 < ... < i_q = j whose consecutive pairs all have colour p,
  for a colouring c of pairs of Fin n by a finite type of colours.
- card_le_of_no_chain: if no monochromatic chain has r steps then n <= r^C (C the number
  of colours). exists_chain: if r^C < n some colour has a chain with exactly r steps.
  This is Barrington-Straubing Lemma 3.1 with their proof (the vector of longest chain
  lengths; here via Nat.findGreatest), in the form "n > r^C". PROOF.md applies it with
  C <= |S|^(2K) colours and n = L'.
- PChain.exists_fun, exists_chain_fun: the chain as a strictly increasing a : Fin (r+1)
  -> Fin n with c (a e) (a (e+1)) = p for all e < r.
- segment_product, segment_product_reverse: if the value seg i j b emitted on the segment
  between consecutive chain points depends only on the letter b (monochromatic chain),
  then the product over the chain's segments of seg (a e) (a (e+1)) (w e) equals the
  product of phi (w e), in order or reversed. This is the abstract form of "on the e-th
  segment it emits the product recorded by the colour, which is phi_s(w_e)". A "segment
  program" is just the function seg; that a real sweep reads a segment's positions
  consecutively, so that such a seg exists, is NOT formalized.
Step 5 (counting):
- card_image_circuits: lists of G gates, each one of 3 kinds reading two of G + n wires,
  number (3 (G+n)^2)^G, so at most that many tables are computed, for ANY evaluation map.
  (PROOF.md's bound 2^(G(2 log2(G+n)+2)) is this number bounded above; the logarithmic
  form is not in Lean.)
- fibre_le_of_factor: if the table is an injective function g of a part pi(omega) of the
  content assignment, its fibres are no larger than those of pi. This is "X(u) for a
  fixed chain is an injective image of B independent uniform bits".
- exists_avoiding: union bound in counting form: if (number of chains) x (number of bad
  tables) x (fibre size F) < (number of content assignments), some assignment gives a
  table outside the bad set for every chain. With bad = tables of at most G gates,
  F = |Omega| / 2^B and the chain count at most 2^(n(r+1)), the hypothesis is condition (*)
  of PROOF.md; that translation is by hand.
- Three small instances at the end (5 points and 2 colours give a 2-step chain; ZMod 2
  satisfies x^2 = x so the words have equal images; the counts of ones).

## Added after the review
- Bridge from the chain lemma to the segment hypothesis: exists_mono_segments (j sweeps,
  values in a finite monoid M: with more than r^(|M|^(2j)) points there is a chain on
  which every sweep's segment value depends on the letter only), and
  exists_mono_segments_of_le for j <= K, giving PROOF.md's bound r^(|S|^(2K)).
- Glue between lists and sequences: segment_product_list, and segments_wordU_eq (on a
  monochromatic chain with 2t + mq segments the product of segment values is the same
  for the two words, one upward sweep).
- Circuits concretely: gateVal, wires, evalTable (a circuit is a list of G gates, kind
  0/1/other = AND/OR/NOT, gate i appended after the n inputs and earlier gates, output =
  last wire; a wire that does not exist yet reads as false, which only enlarges the
  class); tablesExact, tablesAtMost; card_tablesAtMost_le: at most (G+1)(3(G+n)^2)^G
  tables have circuits with at most G gates; complexity X = least number of gates;
  mem_tablesAtMost_of_complexity_le; exists_avoiding_circuits = the union bound with this
  count. NOTE: instead of a padding lemma (a circuit with fewer gates padded to exactly
  G) the count is taken over all sizes up to G, which costs the factor G + 1; PROOF.md's
  2^(G(2 log2(G+n)+2)) absorbs it for G >= 8 since (4/3)^G >= G + 1 there [by hand].
  card_image_circuits (the earlier statement, true for any evaluation map) is kept as a
  lemma. A one-gate AND example is checked by decide.

## Left informal, as agreed
- Step 1 (restrictions of programs) and Step 2 (the Cai-Lipton sweeping lemma).
- The model: programs over a monoid, truth tables, circuit complexity, the sparse upper
  bound C(X_v) <= t l n + n of Step 5(a), and the fact that the chain's X(u) is an
  injective image of the contents.
- Step 5(c) and Step 6: the parameter inequalities; in particular, named explicitly
  [per review]: that s_0..s_j do not depend on the word w; that the fibre size is
  F = |Omega| / 2^B because Omega is a product of independent contents; that the number
  of chains is at most L'^(r+1) <= 2^(n(r+1)); and that (3(G+n)^2)^G <= 2^(G(2 log2(G+n)+2))
  (now with the factor G + 1 of the Lean count).
- That every table has SOME circuit (complexity is defined as an infimum; the lemma
  mem_tablesAtMost_of_complexity_le assumes it).
- The assembly of the pieces into the theorem.
So what Lean certifies is: the algebraic identity, the chain lemma with its bound, the
abstract homomorphism property, and the abstract union bound. It does not certify the
theorem of 392.
