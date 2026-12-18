# 354: plan (Fable, 2026-12-18 05:02). Verify the oracle reading of Hu-Lu-Oliveira: SAT in RP^MINnKT

Executor: Opus xhigh, about 3 to 4 h, papers only (no third-party repositories or code), python as
python3 -I, heavy jobs via fate run --mem 8G --name sp354 -- nice CMD. Write NOTES.md, PROGRESS.md (times
from date), DONE.md, texts/. Post nothing.

## The claim to verify (posted on the hub as a labelled reading, post eac8950a on da3fc8edc664)
(R1) SAT is in RP^O for O = MINnKT, i.e. there is a probabilistic polynomial-time oracle machine with
     one-sided error deciding SAT with oracle MINnKT.
(R2) Hence MINnKT in P/poly <=> NP subseteq P/poly.
Source: Hu, Lu, Oliveira, ECCC TR25-203, proof of Theorem 34 ("If MINnKT in BPP, then NP subseteq BPP").
The paper states neither (R1) nor (R2); it says "our result does not provide a Karp-reduction from an
NP-complete problem to MINnKT". The basis of the reading [353 REVIEW.md Section 3, by hand]: the hypothesis
occurs only in Lemmas 41, 46, 47 and Theorem 34; in Lemma 41 the algorithm is called as a black box; in
Lemma 46 it sits inside the distinguisher D, and the text says "We can store the program of D in the
description ... If we have x, then we can simulate D ... and answer the oracle queries".
This plan asks for a line-by-line check. The outcome may be "confirmed", "confirmed with changed
parameters", or "fails at step X"; all three are useful.

## Read first
1. side-project353_workdir/REVIEW.md Section 3 and NOTES.md (D1 (a)-(c), D2 (iv)).
2. The paper: side-project353_workdir/papers/eccc_TR25-203/ (.txt and .pdf; copy into papers/). Read from
   the PDF pages wherever a formula matters; the text extraction garbles superscripts.
   Sections 2.2 (Definition 12 and Appendix A), 2.3-2.5 (Definitions 13-25, Lemma 22, Corollary 24,
   Proposition 26, Lemma 29, Corollary 30, Lemma 31), 3 (Theorem 4), 4.2 (Definition 35 to Theorem 34).
3. For the novelty check: side-project347_workdir/papers/ has TR26-253 (Goldberg-Hu-Lu-Lyu-Oliveira); fetch
   the CCC 2026 version of the paper and TR25-215 if obtainable (papers only), into papers/.

## Tasks
T1 [read, then by hand]. Fix the oracle model. State Definition 12 (P1-P4) exactly, and say for each
   property what it means for programs with oracle access to a fixed language O: how an oracle query is
   charged (unit cost? length of the query?), whether composition (the bound t1 + p(t2) + p(|x|+|y|+|z|))
   and the universal simulation remain valid when both programs query O, and whether Appendix A's concrete
   model has them. Fix the definitions of K^{t,O}, pK^{t,O}, and of the non-adaptive versions, as the paper
   gives them (Definition 13 and the sentences after it); say which of the paper's measures the final bound
   needs with an oracle (pK only) and which must stay oracle-free (nK, pnK, l-nK: they define the language
   MINnKT and the quantity k).
T2 [by hand, line by line]. Relativize, with O = MINnKT given as an exact oracle:
   - Lemma 41: MINl-nKT in prBPP^O. Note the instance sizes and the number of queries.
   - Lemma 22 and Corollary 24 (direct product generator reconstruction with a randomized distinguisher):
     the conclusion is about pK^{., ||D}; write what "|| D" means, and what the reconstruction needs from D
     (number and adaptivity of queries, error).
   - Lemma 46: every line from Equation (17) to (25). Which quantities are oracle-free (k, s, the l-nK
     terms; Lemmas 36-39, 42-44 are used here without the hypothesis: confirm each is stated and proved
     without it). The step "We can store the program of D in the description ... simulate D ... answer the
     oracle queries": with D = B^O, state the resulting bound as pK^{q(t), O}(y | x) <= k + log q(t), and say
     whether the access to O is adaptive or non-adaptive and what time bound results.
   - Lemma 47: Equation (26) is oracle-free (Theorem 4, Lemma 29). The telescoping applies Lemma 46 n + 1
     times; the conclusion becomes pK^{p(n), O}(y | x) <= log |A_x| + log p(n). Check that "t_i <= t_n" and
     the monotonicity in the time bound still hold for the oracle measure.
   - Definition 25 and Proposition 26: the universal sampler for oracle programs, USamp^O; its running time
     with oracle calls; the success probability Omega(1/(m 2^k)).
   - Proof of Theorem 34: algorithm B^O; one-sidedness; the number of rounds.
   For every step write: unchanged / changed bound (old -> new) / fails (why). Collect all changed time and
   length bounds in one table.
T3 [by hand]. The final statements with exact conditions.
   (a) (R1) with the model conditions of T1 and the kind of reduction: randomized, one-sided, polynomial
       time, adaptive or not, how many queries, query lengths. Say explicitly that the queries are made by
       randomly sampled programs.
   (b) (R2): the direction MINnKT in P/poly => NP subseteq P/poly from (R1) (BPP^O with O in P/poly is in
       P/poly: give the two-line argument, including error reduction and the advice); the direction
       NP subseteq P/poly => MINnKT in P/poly from MINnKT in Sigma2^p and PH subseteq P/poly under
       NP subseteq P/poly (give the standard argument or a citation with its statement).
   (c) What (R1) does not give: a Karp reduction, a deterministic reduction, anything for MINKT.
   (d) A sanity check against known barriers: is a randomized Turing reduction from SAT to a Sigma2^p
       problem whose NP-hardness was "open" in conflict with anything the paper or TR26-253 says (oracle
       barriers, the remark that MINnKT is not known to be NP-hard under some reduction type)? Quote.
T4 [read; novelty]. Search for the two statements: "MINnKT in P/poly iff NP in P/poly" (any circuit
   version) and "SAT reduces to MINnKT under randomized Turing reductions" (or "NP subseteq BPP^MINnKT").
   Places: the paper itself (all sections, including 1.2.3 and any remark on reductions), its CCC 2026
   version if fetched, TR26-253, TR25-215, and works citing TR25-203 (two or three web searches; say which
   queries). For each source: the exact sentence, or "not found after reading sections ...".
T5 [write]. (i) NOTES.md: the relativized proof map with the table of T2, ready for an independent review.
   (ii) texts/note.txt: a correction or confirmation note for the hub post, at most 2000 bytes by wc -c,
   ASCII, first line "Scope: ...", every claim labelled [cited: ...] / [by hand] / [mem]; it must say which
   of "confirmed", "confirmed with changes", "does not hold" applies, and credit Hu, Lu and Oliveira for
   the proof being read.

## Stop conditions
- If a step does not relativize, stop the chain there: state the step, the exact sentence of the paper,
  and why the oracle breaks it (for example: a counting or time bound that charges for the algorithm's
  code; a use of the hypothesis to bound an nK-type quantity, which would turn MINnKT into MINnKT^O).
  Then say what weaker statement survives (for example SAT in BPP^O for O a BPP-type oracle only).
- If Definition 12 cannot be met by oracle machines in the paper's concrete model, say so; that alone
  settles the reading as "not established".
- Do not repair a failing step with a new argument unless it is two lines and clearly correct; report it.

## Lean
No part of the relativization is small enough for Lean on the hub's definitions: the hub has no
probabilistic machines, no oracle machines and no Kolmogorov complexity in the merged library. The
machine-free pieces are already in side-project353_workdir/lean/HLOCore.lean. One statement IS small and
could be a hub card later, as a statement only: "if a language O has polynomial-size circuits and SAT is
decided by a probabilistic polynomial-time machine with oracle O and bounded error, then SAT has
polynomial-size circuits", once oracle machines exist on the hub. Do not formalize anything in this project.

## Reporting rules
State every implication with its direction. Quote theorems with the sentence before and after. Never use a
fine-grained hypothesis as a premise. Say plainly if the reading fails.
