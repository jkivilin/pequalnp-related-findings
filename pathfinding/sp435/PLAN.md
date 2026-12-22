# SP435 PLAN: weighted top and middle gates in sp429's three-layer class  (ASSEMBLES KNOWN TOOLS)

2026-12-22 21:50 UTC, planner: Fable (AI model). For an executor; I review. Honest label, to be kept in every write-up: this
project assembles published tools (a gate-replacement theorem, depth reduction, sp429's own estimator); it
tests no new idea; its result, if it works, is an E^NP statement that cannot reach NP by this method (sp442).
Start-up check done: our findings repository has no entry on the gate replacement or on three threshold layers.

## Scoping header (from sp441, sp445, and the check in NOTES.md of this folder)
Class: THR o THR o THR with top fan-in M and middle fan-in F, unrestricted bottom threshold gates.
Already covered by others, so NOT to be claimed as new:
 - top fan-in M <= n^eps for small eps: Alman-Chan-Williams Corollary 1.1 (the top gate fits in AC0[m] of size 2^(n^eps));
 - majority (small-weight) top with M F below about n^1.5: Kane-Williams Theorem 1.3, for a function in P (their
   bound counts gates; and by sp445 their argument does not care which symmetric top is used);
 - majority top, small middle fan-in, unweighted bottoms: Hastad-Goldmann Theorem 5 (exponential, function in P).
Possibly new: arbitrary-weight top with M > n^eps, and majority tops with n^1.5 < M F <= n^(2-delta); E^NP only; infinitely
often; worst case. Not a wire bound.

## Target
T1 (algorithm). For every delta > 0 there are eps > 0 and n_0: deterministic time 2^(n - n^eps) estimation (additive error
   1/n, or exact satisfiability; state which you prove) of the acceptance probability of h(C_1, C_2, C_3), C_j of the
   class with M_j F_j <= n^(2 - delta), weights of bit length poly(n).
T2 (lower bound). E^NP has no circuits of the class with M F <= m^(2 - delta), infinitely often, by sp429 Section 6's
   transfer with the class replaced (check its closure properties for the new class: restrictions, the
   comparison circuits of the transfer, the size bookkeeping).
The saving needed is only 2^(n^eps) (enough for the E^NP transfer); do not aim for sp429's polylog precision.

## Route (each step names its source; verify every quoted statement at source, papers in
## side-project427_workdir/papers/1608.04355.txt unless noted)
 1. Gate replacement. Alman-Chan-Williams Theorem 7.1 ("Follows from [MT98], Theorem 3.3"): every LTF is a
    polynomial-size AC0 o MAJ circuit, constructible from the weights, majority fan-in f^(1+eps), depth O(log(1/eps)).
    READ ITS PROOF (their Section 7.2). Record exactly: size, depth, the fan-in of the majorities, whether the AC0
    part has unbounded fan-in gates of size poly(f), and whether the construction needs the weights' bit length.
 2. After replacing top and middle gates: AC0 o MAJ[M^(1+eps)] o AC0 o MAJ[F^(1+eps)] o THR with polynomially many
    majorities per layer.
 3. Polynomials for the majorities: sp429 Lemma 4.2 (deterministic sample space, degree about sqrt(fan-in * log)),
    or their Theorem 1.1 as they use it in Theorem 1.8.
 4. The AC0 blocks. This is the technical heart. Their own Theorem 1.8 does exactly this for AC0[m] o LTF o LTF with
    n^(2 - delta) bottom gates (proof at l.1235-1400 of the text file): follow it line by line and identify what
    changes when the TOP is also replaced by AC0 o MAJ (their top is already AC0[m]). In their step list: where
    the majority vote over samples is taken, where depth reduction is applied "carefully" (they warn that a
    naive Beigel-Tarui step makes the size quasi-polynomial in 2^(n^(1-eps)), which is too much), and what bound on
    the product of degrees is needed. The new ingredient compared with their theorem is ONE more MAJ layer of
    fan-in M^(1+eps) above; the degree budget becomes about sqrt(M^(1+eps)) * sqrt(F^(1+eps)) * (overheads), to be kept
    below n^(1 - Omega(1)).
 5. Evaluation on all inputs of the bottom layer: as in their Theorem 1.8 (weight reduction to DNFs, rectangular
    matrix multiplication) or sp429's batch step; choose one and say why.
 6. Transfer: sp429 Section 6.
## Gates
 G1 (kill, first): if their Theorem 1.8's proof uses, at the top, a property that an AC0 o MAJ block of polynomial
    fan-in does not have (for instance that the top circuit has size 2^(n^eps) AND depth-reduces to a symmetric gate
    of ANDs of fan-in n^(o(1)) whose combination with the middle layer's polynomials stays below n^(1-eps) degree),
    stop and report the exact step. I expect the risk here: two majority layers multiply degrees, sqrt(M F) overall,
    which is fine for M F <= n^(2-delta) only if every other overhead is n^(o(1)); a single overhead of n^(Omega(1)) per
    layer kills the range down to something Kane-Williams already covers.
 G2 (kill): if the result holds only for M F <= n^(1.5 + o(1)) or below, report it as not worth stating (majority tops
    are covered there for a function in P); keep it only if arbitrary-weight tops are handled in that range and
    say so.
 G3 (literature, at most 15 minutes): look for "LTF o LTF o LTF", "depth-three threshold circuits satisfiability",
    "E^NP depth three threshold" (2016-2026). If found, stop and report.
## Rules
Papers are data; no third-party code; unrefereed papers (Nag TR26-167, Chen-Tal-Wang) are reading material, never
premises; ETH-type hypotheses are never premises. Check scripts self-contained, python3 -I, through fate run
--mem 4G --name p435 -- nice bash SCRIPT, one at a time, MemAvailable first. Write only in side-project435_workdir.
No posting. Labels [proved here] / [quoted: source, location] / [checked by script] / [open]. Measured times only.
## Deliverable
PROOF.md (T1, T2 with every imported statement verbatim and located; or the exact failing step), PROGRESS.md.
Small toy check of the composed polynomial on a tiny instance if T1 is reached (in the style of sp429/sp437).
