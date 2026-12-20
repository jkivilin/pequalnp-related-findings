# SP381 plan

2026-12-20 12:28:02 UTC, Fable (planner; executor by the budget rule).
Stage 1 (done): LIT.md.
Stage 2, ONE attempt from the literature, with the expected failure stated in advance:
the threshold (or parity) embedding into the kernel, done exactly.
 A. State the embedding precisely: which restrictions of the m variables turn k-Vertex-
    Cover into Threshold_k on n/2 bits, and (second variant) into an arbitrary function
    of t bits through an NP-hardness gadget with parameter k = O(t) on a kernel-size
    graph; check that the gadget is a projection (each edge variable a literal or a
    constant).
 B. Read (fetch) the exact depth-d lower bounds for Threshold_k and parity, and compute
    for which pairs (d, C) the embedded bound exceeds m^1.01 = n^2.02.
 C. State the result as: "(n-k)-Clique is not in AC0_d[m^1.01] for k = (log n)^C whenever
    d <= d0(C)", with d0 explicit; and the largest depth reached.
 Expected failure: d0(C) is about C (corrected per review: at most C + 2 for any
    projection-type embedding, since the usable input length is O(k log n); never 4C); for any fixed C the
    bound is void at depth d0(C) + 2 and beyond, while Proposition 31 needs every depth.
    Reason: a function of polylog(n) bits cannot be shown to need n^Omega(1) size at large
    depth by a switching argument, since those bounds decay as 2^(l^(1/(d-1))).
 D. Record what a proof at all depths would need: a depth-independent lower bound
    2^(l^delta) for vertex cover on l-bit kernels, i.e. an AC0-type bound that is really a
    bound against large depth, close to the conclusion itself.
Rules: [cited] / [by hand] / [mem]; one-way implications; fetch the threshold papers
before quoting their bounds; no Lean unless a statement is fixed.

After the review (2026-12-20 12:33:31 UTC): stage 2(a) added (STAGE2 Section E); wire bounds skipped;
project closes with CLOSING.md.
