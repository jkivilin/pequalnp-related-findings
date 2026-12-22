# SP440 PLAN (W'): branching-program lower bounds for MKTP at small thresholds, by Nechiporuk

2026-12-22 19:53 UTC, Fable (AI model). Plan for an executor (a few pages adapting Cheraghchi-Hirahara-Myrisiotis-
Yoshida, "CHMY", STACS 2021 / ECCC TR20-103); I review; then an independent review. Origin: sp436,
whose review judged the target "sound and almost routine; found stated nowhere".
WHAT IT IS NOT: not about MCSP (circuit size); not inside any hardness-magnification frontier
(the branching-program frontier is at N^(2+eps), above Nechiporuk's ceiling); not a path to
P != NP. It is an adaptation of a known method to a parameter range the source does not state.

## Target (exact constants and ranges are part of the work)
For a threshold theta with C log N <= theta <= N (N the input length), and MKTP[theta] = "KT(x) <= theta":
 T1. Every block of Theta(log N) input positions has at least 2^(Omega(theta)) pairwise different
     sub-functions (expected exponent theta/2 - O(log N)).
 T2. Hence, by Nechiporuk (CHMY Theorem 25 and its nondeterministic / parity forms as they use
     them): deterministic branching programs need size Omega(N theta / (log N log theta)); nondeterministic
     and parity branching programs need Omega(N sqrt(theta) / log N).
 T3. The same for Gap-MKTP[theta, theta + c log N], and for Kt if the proof allows; say exactly which.
 Special case to display: theta = (log N)^d gives N (log N)^(d-1) / log log N and N (log N)^(d/2 - 1) (d > 2).
 Upper limit of the method to state: O(N theta / log^2 theta) for MKTP.

## Gates before the proof
 G1. Read CHMY's Section on Nechiporuk for MKTP in full (their Theorems 25, 26, Lemma 28, Corollary
     29 and the nondeterministic / parity variants), in the conference version
     (side-project436_workdir/papers/chmy.txt) and, if obtainable, the full version; confirm that
     their statements fix theta near N and locate every place where theta's size is used.
 G2. Literature: is the small-threshold statement anywhere (the full version; later papers
     citing it; work on MKtP / MKTP lower bounds for branching programs)? The sp436 reviewer
     found none; record what was searched.
 G3. Sanity: at theta = N - O(log N) the result must reproduce CHMY's Theorem 4 up to constants
     (N^2 / log^2 N and N^1.5 / log N), not exceed it; at theta below about log N the statement must
     become trivial, not false (very small thresholds make MKTP easy).

## Proof outline to follow (deviations reported)
 - Restrictions: the positions outside the block hold tau Kolmogorov-random strings of
   v = Theta(log N) bits each, followed by padding that costs O(log N) to describe, with tau v about theta.
 - YES side: if the block equals one of the tau strings, KT is at most tau v + O(log N) <= theta.
 - NO side: for a random block content, KT exceeds theta by symmetry of information, as in their
   Lemma 28, now with the padded string.
 - Counting distinct sub-functions as in their Corollary 29; then Nechiporuk.
 - The gap version: check that the NO side clears theta + c log N.
## Deliverable, rules
PROOF.md: statements; every imported statement quoted with its place; own steps [proved here];
a comparison table with CHMY at theta near N; what was not checked at source. No Lean, no compute
beyond tiny arithmetic checks. Measured time reported.
## Success, kill
Success: T1 and T2 proved for an explicit range of theta. Kill: a step of their proof needs theta
near N in an essential way (then the write-up says which step and why), or G2 finds it.
