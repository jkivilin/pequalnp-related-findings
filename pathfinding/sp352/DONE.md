# Side project 352: done. Signed and q-phase decoders: weaker hypotheses, q >= 3, larger numerics
Executor: Opus (plan by Fable). Nothing posted. No git. Heavy jobs ran under fate (sp352). System python3
(numpy 2.3.5, scipy 1.16.3) was used with -I; nothing installed. Third-party code: none opened.
Everything that uses Xiao (arXiv 2612.22450 v1, unrefereed) is conditional on him; Shmalo (Zenodo 24782993)
is unrefereed and its proof was produced by AI agents (its own statement).

## Results
T1 [by hand; THEOREMS.md Sections 0-1]. Theorem A (q = 2): the sup-norm hypothesis is replaced by the mass
mu of the 4L largest v_i^2, and the small-coordinate fraction tau is a parameter. Exact condition:
   tau + 2L/n + 2 max(1/lam1, 2/g) (2 lam1 + Delta) mu / eps0^2 <= 1/20
(special form tau + 2L/n + 12 Delta mu n^kappa / eps0^2 <= 1/20 when lam1 >= 1, g >= n^(-kappa)). The proof is
Lemma 0 (Xiao's Lemma 5.1, sharpened: the coordinates in I are counted directly, so ||x - v||^2 <= 2 E0/g).
Best choice for real-Gaussian-like coordinates: eps0 = 0.0418, tau = 0.0333; the L-constant improves on 351's
Theorem 3 by a factor of about 90 (L <= 2.1e-7 gamma0 n^(1/3)/r, r ~ 2 ln n, gap gamma0 n^(-2/3)).
T2 [by hand; THEOREMS.md Section 2]. Theorem B (q >= 3), complete with decoder, equivariance on every input
(ties, zero coordinates, H = 0, non-unique maximisers), probability space ((alpha, theta) fixed once, labeling
uniform), and explicit failure bound
   h0^2 + exp(L ln(1+(q-1)m) - h0^2 sin^2(q beta/2)/((1+2q)^2 eta_H^2)) + exp(-2 n t0^2)
under (C1)-(C3) and a deterministic condition (D). (C3) needs only small MODULUS; closeness to a rounding
boundary is handled by the random offsets. Largest L: L^2 ln(qm) r <= c g n, i.e. n^(1/6)/log n at the
Tracy-Widom scale (351's sketch confirmed). The factor against q = 2 comes only from the union bound over the
exp(L log m) perturbations in the phase step. A per-coordinate argument (global rotation error at most
beta/2, separate from coordinate errors) improves the constants over a direct transcription of Xiao (5.6).
Stop condition checked: no step needs unitary invariance (that entered Xiao only via (5.3), replaced by
(C2)-(C3)). Corollary C (THEOREMS.md Section 3): Tseitin mod q, prime q != p, depth-d size
exp(n^((1/6 - o(1))/d)) with 3qn/2 variables, conditional on the hypotheses for 3/4 of labelings, Xiao's
Proposition 3.2 (constant-width form for q >= 5, from 350) and Lemma 4.2.
Extra [by hand, SKETCH, not reviewed]: Proposition B' (THEOREMS.md 2.5). Splitting w~_a - v into a part in the
top-K eigenspace (one Gaussian process, Dudley chaining, no union bound) and a bulk remainder (union bound)
raises the exponent to 1/4 under an added rigidity hypothesis (C4) lam1 - lam_k >= g_k, k <= K+1. Numerics
support (C4)'s shape (median n^(2/3)(lam1 - lam_k)/(k-1)^(2/3) in [0.80, 1.18], k <= 12).
T3 [computed, floating point; NOTES.md T3]. Sparse ARPACK, validated against dense LAPACK. n up to 5*10^5
(q = 2) and 2*10^5 (q = 3, 5), about 4,200 graph samples in all: n^(2/3) gap median 0.6-0.9 at every n and q; mass of the
4L largest coordinates and small-coordinate fractions equal to the Gaussian values to 2-3 digits for
L = n^(1/3), n^(1/4) and all six eps0. Stability (q = 2, n = 2000, 5000): both the plain and an approximate
max-min decoder change more than 5% of labels in 303-304 of 306 cases for L >= 7; this is far outside the
theorems' regime (L >= 1 needs n ~ 1e30), so it neither supports nor refutes them. Plain decoder to
n = 5*10^4: random flips change ~sqrt(L) n^(-0.35) of the labels; greedy flips with L = 16 change ~1/3 at
every n tested.
T4 [read; NOTES.md T4]. Huang-Yau (arXiv 2102.00963, fetched), He-Huang-Yau, Shmalo. Verdict: (S2) for
signings "no obstacle found" at the outline level of Huang-Yau Sections 2-6 (tree gauge; signed and
q-phase omega_3 >= 1 checked here in sketch; resampling with signs carried along; gauge-invariant
self-consistent equation; the trivial eigenvalue enters only the eigenvalue part, Section 7); (S1) and
(S3) "need new work at the edge-universality step": He-Huang-Yau use HMY's rigidity and loop-equation
estimates as black boxes, which have no signed version; Shmalo's moment method gives the TW law only.

## What is proved, what is evidence
Proved by hand (pending independent review): Lemma 0, Theorem A, Theorem B, Corollary B1, the conditional
Corollaries A and C. Sketch only: Proposition B', the signed omega_3 computation, the T4 bookkeeping claims.
Evidence only: all of T3; out/lemma0_check.txt (Lemma 0's inequalities on 90,000 sampled vectors with an
exact inner minimum, q = 2, 3, 5, n = 100: no violation).

## For the coordinator to double-check
1. THEOREMS.md Section 4 lists the five places a reviewer should look first (Lemma 0's LP step and (iii),
   the two Bad sets in Theorem A, the beta/2 split in Theorem B Step 3, the union bound over P_L including
   a = 0 with lines fixed before (alpha, theta), the width-q edge clauses for q >= 5).
2. Proposition B' cites Dudley's inequality from memory; its exponent count is [by hand].
3. T4 is an outline-level reading; Huang-Yau Sections 5-6 were not read line by line.
4. The q = 2 n^(2/3)-gap tail at n = 5*10^5: 3 of the first 8 samples were below 0.25; with 24 more,
   3 of 32 (9%, against 7% at n = 2*10^4). Nothing to check unless the tail matters for a statement.
5. texts/qphase_decoder.txt (post-ready, ASCII, under 2000 bytes) has no AI-disclosure line; add one if it
   goes to Discussions.
6. Install note for pnp-tools/APPROACH.md, if wanted: none (system python3 has scipy).

Posting (coordinator): this project was posted on the hub after this file was written; see the sp352 row of ../README.md.
