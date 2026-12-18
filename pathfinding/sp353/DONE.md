# 353 DONE: Hu-Lu-Oliveira (ECCC TR25-203), read to the point where it stops

Executor: Opus, 2026-12-18, 02:23-02:58 UTC (clock of this machine). Nothing posted, no git, no hub writes.

## What was read

- TR25-203 (copied to `papers/eccc_TR25-203/`): Sections 1.1-1.3, 2 (all), 3.1-3.3, 4 (all, every
  lemma of the hard direction), 5.1 (Lemma 48 only), 6 (all), Appendix A, Appendix B, Appendix C
  (Definition 60, Theorem 61, the comparison paragraph). PDF pages 4, 27, 31, 34 checked against the
  text extraction for the formulas of Theorem 1, Lemma 41, Lemma 46, Lemma 47.
- For D2 only (already in `side-project347_workdir/papers/`, nothing new fetched): TR26-253
  (Goldberg-Hu-Lu-Lyu-Oliveira, the follow-up that cites this paper as [HLO26]): abstract,
  Sections 1.1-1.4, Section 3.1.1-3.1.2 opening; TR22-119 (Hirahara, partial MCSP): pages 1-5 and
  the CMMSA overview on page 11; TR26-051 (Liu-Mazor-Pass): one sentence on page 13.
- Hub (read only): Defs/MetaComplexity.lean, Defs/MetaComplexitySparse.lean; statements of
  L-meta-047, 054, 055, 021, 023; record 0f09df449bbd and its 33 thread items; records dc59d5d7e0da,
  cbbdb81db546, f7d5c9128388 (the accepted K^t / Gen U records) and 18b0353f5827 (open survey, no
  thread items).

## Deliverables

- D1, D2, D3: `NOTES.md` (D1 sections (a)-(d) with quotes and page numbers; D2 table of
  directions and (i)-(iv); D3 verdict, Lean table, hub comparison).
- D3 Lean: `lean/HLOCore.lean` (379 lines, Mathlib only), compile log `lean/HLOCore.compile.log`.
  12 theorems: describes_unique, card_described_le, guessCheck_describes, hash_isolation,
  language_compression_core, linear_collision, language_compression_linear, LeC_mono,
  lemma43_threshold, lemma43, lemma36_bound, telescope. Compiled with
  `fate run --mem 8G --name sp353 -- nice lake env lean` from pequalnp-proofs/lean; exit 0, no
  warnings, no sorry, no native_decide; `#print axioms`: none or [propext, Classical.choice,
  Quot.sound] for each. sha256 dca794da1eb96996635512cf81d2b915428d467b7affe414c6a15a187a0c08ef.
- D4: `texts/cards.txt` (5 cards: 2 definition, 2 prove cards already proved here, 1 cited) and
  `texts/post.txt` (1969 bytes by wc -c, ASCII, first line "Scope: ...", every item labelled,
  no word from the banned list; checked by grep).
- D5 (toy, NOTES D5): `scripts/toy_isolation.py`, output `scripts/toy_isolation.out`. Exact
  isolation probabilities for GF(2)-linear hashing on five sets A ⊆ {0,1}^12 (|A| = 18..32): every
  member needs k with k − log2 |A| in [1.83, 2.19] for probability ≥ 2/3, and at
  k = ⌈log2 |A|⌉ + 2 the minimum is 0.78-0.87 ≥ 3/4, as the Lean union bound guarantees. A toy:
  no time bounds. A first run with larger sets was stopped for running time and the sets reduced.

## Main findings

1. [cited] Theorem 1, MINnKT ∈ BPP ⇔ NP ⊆ BPP, holds on a "strongly efficient" model (Definition 12,
   P1-P4; Appendix A gives one). The easy direction is MINnKT ∈ Σ2^p plus [Ko82]; MINnKT ∈ NP is
   not shown (the all-guesses clause is universal).
2. [cited + by hand] The hard direction maps no SAT instance to MINnKT. Under MINnKT ∈ BPP, every
   SAT witness has pK^{p(n)}(y | x) ≤ log |Ax| + log p(n) (Lemma 47), and a universal sampler finds
   witnesses; the sampler never calls the MINnKT algorithm, which serves only as a distinguisher
   inside the analysis (Lemma 46, DPG reconstruction). The algorithm has one-sided error, so the
   proof gives NP ⊆ RP.
3. [by hand] Directions: MINnKT ∉ BPP ⇔ NP ⊄ BPP; MINnKT ∉ P ⇒ P ≠ NP (true for any PH problem,
   owes nothing to the hard direction); P ≠ NP ⇒ MINnKT ∉ P only under BPP = P. Theorem 1 moves
   no target.
4. [by hand] Nondeterminism is used in Eq. (26) (language compression by guess-and-check against a
   hash value, Theorem 4). For MINKT the matching pK^t compression is not known, and the paper's
   Theorem 5 ties even its average-case form to Unary-NP ⊆ BPP.
5. [cited TR26-253] The gap obstacle (standard gap with NO at time poly(t) against mild gap with NO
   at time t + poly(n)) is, for pK with PH oracles, equivalent to excluding PH-Heuristica and has
   an oracle barrier.
6. [by hand] D3 stop condition met in part: no "small description iff small cover" core exists in
   the hard direction (the NP content sits in the computational Lemma 46). What is machine-free was
   isolated and proved [Lean]: Theorem 4's combinatorial core (with a concrete GF(2)-linear family),
   Lemma 43 for an arbitrary complexity function, the Lemma 36 counting, the Lemma 47 telescoping.
   By contrast Hirahara's partial-MINKT reduction (TR22-119, from CMMSA) does have a
   covering-type core, as do L-meta-047/054.

## Uncertain; for the coordinator to double-check

1. UNVERIFIED reading, kept out of the texts: giving the programs oracle access to MINnKT seems to
   turn the proof into SAT ∈ BPP^{MINnKT} (a randomized Turing reduction whose queries are made by
   sampled programs); if right, MINnKT ∈ P/poly ⇔ NP ⊆ P/poly would follow. The paper only says it
   gives no Karp reduction. TR26-253 says its analogous correspondences relativize, which supports
   the reading. A second reader should check Lemma 41, Corollary 24 and Proposition 26 with an
   oracle before any use. (NOTES D1(c), D2(iv).)
2. Lemma 41 prints the MINnKT call as A(x ◦ R_i, 1^s, 1^t); by Definition 35 it should be 1^{s+ℓ}.
   Looks like a harmless typo (PDF p. 27 checked).
3. Ko's barrier for MINKT is cited second-hand (TR22-119 for MINLT, TR26-051 for "a version of
   MKTP"); [Ko91] itself was not read. "BPP = P from circuit lower bounds for E" is [mem].
4. The paper version read is the ECCC report of November 24, 2025; the CCC 2026 version was not
   seen. TR26-253 cites "[HLO26, Lemma 69]" and "[HLO26, Lemma 74]", which match the appendix
   numbering of the ECCC version, so the numbering seems stable.
5. Post item 3 says the SAT algorithm makes no MINnKT queries: true for the algorithm in the proof
   of Theorem 34 (p. 35); worth a glance before posting.
6. Cards 3 and 4 are already proved here; if they go to the hub as hand-ins, the file is
   Mathlib-only and self-contained, but it was not checked against any task CLOSURE.

Posting (coordinator): this project was posted on the hub after this file was written; see the sp353 row of ../README.md.
