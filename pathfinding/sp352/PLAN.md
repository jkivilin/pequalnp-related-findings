# 352: plan (Fable, 2026-12-18 03:08). Tightening the signed-decoder programme: weaker hypotheses, q >= 3, larger numerics

Executor: Opus xhigh, about 4 h, 8 GB per job (fate run --mem 8G --name sp352 -- nice CMD), papers only (no
third-party repositories or code), python as python3 -I (the pnp-tools venv has numpy; check whether it has
scipy before relying on it). Write NOTES.md, PROGRESS.md (times from date), DONE.md, scripts/, texts/.
Post nothing. Everything that uses Xiao's lemmas is conditional on them; say so in every statement.

## Why this project
351 reduced "AC0[p]-Frege lower bounds for Tseitin mod 2 on random 3-regular graphs" to Xiao's lemmas plus
three spectral statements (S1)-(S3) about random signings, two of which nobody has claimed. I rank the
options: (a) work on the hypotheses first, (b) the q >= 3 version second, (c) other lines not now (I have
no concrete idea there). The brief combines the parts of (a) and (b) that an executor can finish; it does
not ask for a proof of (S2) or (S3), which is research-level random matrix theory.

## Read first
1. side-project351_workdir/NOTES.md sections 9 to 14 (Theorem 3 in Section 10 is the object), then 0 to 3.
2. side-project349_workdir/VERDICT.md (what was checked in Xiao's paper) and
   side-project349_workdir/papers/arxiv_2612.22450.txt, Sections 4 and 5 (Lemmas 4.1, 5.1, 5.2).
3. side-project350_workdir/NOTES.md Section 2 (clauses of any width) only if needed.
4. Sources in side-project351_workdir/papers/: zenodo_signed.txt (Shmalo), a2412.20263.txt
   (Huang-McKenzie-Yau), a2502.08897.txt (He-Huang-Yau), a2508.17838.txt (Liu-Zou).
Hub state [grep by Fable on 18 Dec]: the merged library has no Tseitin definition, no Frege system with MOD
gates, no "local evaluation" and nothing spectral on signed graphs; our posts are on card 1e446bfdea06
(the Xiao check, the Count_q remark, the signed-decoder question). So nothing here duplicates the hub.

## Tasks, in order
T1 [prove by hand; small]. Weaken (S2) in Theorem 3. The proof uses the sup-norm only to bound the mass
   ||v_K||^2 of at most 4L coordinates. Restate with
   (S2') the 4L largest values of |v_i|^2 sum to at most mu,
   and the parametrised (S3) (at most theta n coordinates below eps0 n^(-1/2)), and give the exact condition
   on (L, mu, kappa, theta, eps0) under which the conclusion (at most n/20 changed labels) holds. Then choose
   theta and eps0 to maximise the constant in L for Gaussian-like coordinates (P(|Z| < eps0) = theta).
   Deliverable: the theorem with proof, every constant explicit; a table of the best constants.
T2 [prove by hand; the main task]. Theorem 3 for q >= 3. Matrix A(c)_{uv} = zeta^(c_e) (Hermitian, entries
   q-th roots of unity; a uniform labeling gives uniform independent entries). The top eigenvector is
   defined up to a unit complex number, so Xiao's phase fixing is needed: H(w) = sum alpha_i J_q(w_i) with
   fixed Gaussian alpha_i, rotation to make H(w)^q-root positive, rounding of phases with fixed random
   offsets (his Section 5.4, Lemma 5.2). Write the decoder, the conditions on a labeling (complex versions
   of (S1), (S2'), (S3); decide what (S3) must say: small modulus AND closeness to a rounding boundary), the
   probability space (the alpha_i and the offsets are chosen once; the labeling is uniform), and the full
   proof with exponents, including the union bound over at most (1 + qm)^L perturbations. State the largest
   L the argument gives (351's stage-1 sketch says about n^(1/6)); say exactly which step costs the factor
   compared with q = 2. Check equivariance (Xiao (4.1)) and the treatment of ties and zero coordinates.
   Deliverable: theorem and proof ready for an independent review; a corollary in the form of 351's
   Corollary 4 for primes q != p, conditional on the hypotheses and on Xiao's Proposition 3.2 and Lemma 4.2.
T3 [compute; floating point is fine, say so]. Larger and sharper numerics on random 3-regular graphs
   (own code; 351's scripts/sign_spectrum.py and sparse_spectrum.py are the starting point):
   (i) signed ensemble, n up to at least 2*10^4 (sparse symmetric eigensolver or own Lanczos with full
       reorthogonalisation on the top few eigenpairs): n^(2/3) * gap; the mass of the 4L largest
       coordinates for L = n^(1/3) and n^(1/4); the fraction of coordinates below eps0 n^(-1/2) for
       eps0 in {0.003, 0.006, 0.0125, 0.025, 0.05, 0.1}, against the Gaussian values;
   (ii) the same for entries uniform on the q-th roots of unity, q = 3 and 5 (complex Hermitian), against
       complex Gaussian values;
   (iii) a direct stability experiment for q = 2 at n around 2000 to 5000: decode with the plain top
       eigenvector AND with an approximate maximiser over deletions (for instance: iterate "delete the 2L
       coordinates that minimise the Rayleigh numerator, re-optimise on the rest"; say clearly that it is an
       approximation), then flip L edges chosen (1) at random, (2) at the vertices of largest |v_i|,
       (3) greedily to reduce lambda_1, and count changed labels modulo a global flip.
   Deliverable: tables with sample counts; a sentence per table on what it does and does not test.
T4 [read; write at most two pages; no proof expected]. Where would signs enter the known proofs?
   Read the statements and proof outlines of Huang-Yau (CPAM 2024, "Spectrum of random d-regular graphs up
   to the edge"; fetch the arXiv version into papers/), He-Huang-Yau, and Shmalo. List the steps of the
   unsigned delocalization proof and mark each as (A) unchanged under signs, (B) changed but with an obvious
   analogue, (C) genuinely uses the unsigned structure. Things to look at: the trivial eigenvector and
   constant row sums; the local resampling or switching and its invariance; the Green's function on
   tree-like neighbourhoods (on a tree every signing is a gradient, so signed and unsigned local Green's
   functions agree up to a diagonal sign change: check where this is enough); the role of the 2-lift.
   Quote every statement used with the sentence around it. Deliverable: the table and an honest verdict
   ("looks like bookkeeping", "needs a new idea at step X", or "cannot tell").

## Smallest real progress
T2 complete and reviewable; or T1 plus T3 showing which form of the hypotheses is supported at n = 2*10^4.

## Stop conditions
- T2: if a step of Xiao's Lemma 5.2 needs a property that sparse matrices with root-of-unity entries cannot
  have (for instance unitary invariance of the law), stop T2, state the step and what would replace it.
- T3: no single run above 40 minutes; if the sparse eigensolver is unavailable or does not converge, reduce
  n and say so. Do not report a number that was not read from an output file.
- T4: if the arXiv source of Huang-Yau cannot be fetched, do T4 from the papers already in 351's papers/.
- Overall: 4 h. Report negative results plainly.

## Reporting rules
Label every claim [by hand] / [computed, exact or floating point] / [cited: source, theorem] / [mem].
Quote theorems with their hypotheses. Use Xiao's letters: d depth, D degree of the local evaluation, Delta
graph degree. One post-ready text in texts/ (at most 2000 bytes by wc -c, ASCII, first line "Scope: ...")
only if T2 is complete.
