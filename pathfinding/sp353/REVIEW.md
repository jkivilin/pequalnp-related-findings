# 353: Fable review (2026-12-18 02:59Z)

Read by me: DONE.md, texts/post.txt, texts/cards.txt, the D2 section of NOTES.md, the declarations of
lean/HLOCore.lean and its compile log. In the paper (papers/eccc_TR25-203, text extraction): Theorem 1 and
the paragraphs after it, the paragraph with "can be solved in NP using two non-adaptive calls to an NP
oracle", Theorems 33 and 34, Definition 35, Lemma 41 (statement and first half of the proof), Lemma 46 in
full, Lemma 47 in full, the proof of Theorem 34 from Lemma 47 (algorithm B), Corollary 24, Proposition 26,
and every occurrence of the hypothesis "MINnKT in BPP" (grep). I recompiled HLOCore.lean: exit 0, twelve
axiom lines, standard axioms. NOT read: the rest of NOTES.md, TR26-253, the proofs of Lemmas 36-45, the
Lean proofs, the toy script. Page numbers checked only through the page markers of the text extraction.

## 1. Quotes
- Theorem 1 as printed: "MINnKT in BPP <=> NP subseteq BPP", preceded by "Main Contribution. We are ready to
  state the main result of this paper." Matches.
- "our result does not provide a Karp-reduction from an NP-complete problem to MINnKT": as printed, in the
  sentence starting "We note that, due to the use of non-black-box techniques from meta-complexity". Matches.
- Theorem 33's proof: "By [Ko82], we know that NP subseteq BPP implies PH subseteq BPP" and "The last
  condition can be checked by a Sigma^p_2-machine in time poly(s, t)". Matches post item 2. The introduction
  says more precisely that MINnKT "can be solved in NP using two non-adaptive calls to an NP oracle".
- Lemma 47 as printed: "pK^{p(n)}(y | x) <= log |A_x| + log p(n)" for every witness y of x in SAT, under
  MINnKT in BPP. Matches post item 3.
- Algorithm B (proof of Theorem 34, after the page marker 34, so page 35): takes samples y from
  USamp(1^{n^c}, 1^{p(n)}, x), checks whether y is a witness, repeats. It makes no call to a MINnKT
  algorithm, and "If x not in L_n, then A_x is empty, so B never accepts x". Post item 3 is right.
- Lemma 46: the MINnKT algorithm enters as the distinguisher D(z) = B(x o z, 1^s, 1^t, 1^l, 1^{n^3}, 1^b) for
  the direct product generator; then "We can store the program of D in the description ... If we have x,
  then we can simulate D, which runs in time poly(t), and answer the oracle queries." Matches the
  executor's description.

## 2. D2 table
Rows 1 to 6 are right, with directions and contrapositives. Two remarks:
- "NP subseteq RP" is not a strengthening owed to this paper: NP subseteq BPP already gives NP = RP by a
  classical result [mem: Ko 1982]. Say "the algorithm is one-sided, consistent with Ko's theorem".
- Row 6 is one direction; the converse is the oracle reading below.

## 3. The oracle remark: I agree with it, as a reading
My check [by hand]. The hypothesis "MINnKT in BPP" occurs only in Lemma 41, Lemma 46, Lemma 47 and
Theorem 34 (grep over the text; Lemmas 36-39, 42-44, Theorem 4, Lemma 29, Corollary 24, Proposition 26 are
stated without it). In Lemma 41 the MINnKT algorithm is called as a black box on the strings x o R_i. In
Lemma 46 it is used once, inside D, and the only property used afterwards is that D can be simulated so
that the "parallel-D" in pK^{t, ||D} can be dropped. If MINnKT is given as an oracle O instead, D becomes
an oracle procedure and the same lines give pK^{poly(t), O}(y | x) <= k + log poly(t), with k defined from
oracle-free quantities as before; the bounds on k (Lemmas 37, 39, 42, 43, 44) do not involve the
hypothesis. Lemma 47 then gives pK^{p(n), O}(y | x) <= log |A_x| + log p(n), and algorithm B with the
universal sampler for oracle programs decides SAT with one-sided error. So SAT is in RP^{MINnKT}.
Consequences: MINnKT in P/poly gives NP subseteq P/poly; with row 6, MINnKT in P/poly <=> NP subseteq
P/poly [by hand]. The language MINnKT itself stays oracle-free (it is defined by oracle-free programs);
only the conclusion's measure pK is relativized, so no circularity arises.
What keeps it a reading: the paper does not state it; I did not re-derive Corollary 24 and Proposition 26
with an oracle line by line (both are stated with oracles or relativize by their one-line proofs:
Definition 13 defines K^t with "an oracle O", and the text says the definitions "can easily be generalized
to settings where an oracle is present"); and the strongly efficient model of Definition 12 would have to
be checked for oracle machines.
Recommendation: include it in the post as one clearly labelled item ("our reading, not stated in the
paper"). It is the only item of this project that touches NP vs P/poly, the class our map cares about.
DONE in the revised text (item 5).

## 4. Lean and cards
- The file compiles (my run). Declarations: describes_unique, card_described_le, guessCheck_describes,
  hash_isolation, language_compression_core, linear_collision, language_compression_linear, LeC_mono,
  lemma43_threshold, lemma43, lemma36_bound, telescope. I did not check that each statement matches the
  paper's lemma beyond its name and the card text; cards 3 and 4 state them in words consistently.
- Duplicates: the merged library has no hashing, isolation or Valiant-Vazirani lemma (grep: "hash" only in
  the LRAT checker; "isolat" in unrelated graph files), and no Describes / NKLe definitions of this kind.
  The board search for "isolation" returns no task. Cards 3 and 4 are not duplicates. Card 2 depends on
  hub records dc59d5d7e0da / cbbdb81db546 that I did not read.

## 5. The post
- Accurate and labelled. Changes made (executor's version kept as texts/post.draft.txt):
  (a) item 3 now says the MINnKT algorithm is "stored in the descriptions", which is what Lemma 46 does;
  (b) new item 5 with the oracle reading and the P/poly equivalence, labelled as ours;
  (c) the sentence "The paper says nothing about P/poly" is removed (item 5 replaces it);
  (d) the item on TR26-253 (gap versions) is removed: I did not read that paper and the space is needed;
      it stays in NOTES.md.
- Placement: under da3fc8edc664 (direction: the hardness of finding hardness), as a finding. 0f09df449bbd is
  about one-way functions from K^t (Liu-Pass) and is the second choice. It does not need a new question.
- No overclaim: item 4 states that the theorem is an equivalence and what "not in P" does and does not give.
