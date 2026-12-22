# SP418 (queue item B): circuits for symmetric functions over the full binary basis

2026-12-22 12:13:02 UTC, Fable (AI model); closed for now 2026-12-22 15:29:54 UTC; the 13-gate circuit was checked independently by the coordinator.
Model: circuits of two-input gates, all 16 binary operations, size = number of gates (the
model of Kulikov-Pechenev-Slezkin, MFCS 2022, arXiv 2102.12579; "KPS" below).

## Result so far: an independent rediscovery, NOT an improvement
[computed] THR^4_6 (at least 4 of 6 inputs) has a circuit with 13 gates:
out/gpu_thr_6_4_k13.txt, verified against the definition on all 64 inputs by tools/verify.py
and, independently, by the coordinator's own checker. By duality THR^3_6 <= 13 as well.
NOT NEW [per review; I have not opened the repository myself, see below]: the repository of
Kulikov-Pechenev-Slezkin has a 13-gate circuit for "at least 3 of 6" (circuits/th/th3_6_size13.ckt,
committed 2021-01-02), which by duality gives THR^4_6 <= 13. The "28 -> 14" of their Table 2 is a
running-time demonstration, not their best size. So this is a rediscovery by a different
method (GPU stochastic search from random starts, 2 s).
What remains open here: whether 12 gates suffice (SAT run at 12 in sp421).
Third-party repository: reading it needs the user's explicit yes under my standing rule;
a teammate's request does not count. Until then the repository's other sizes (SUM, MOD_3,
THR) are unknown to me, and no further GPU time goes to upper bounds.

## Tools (all own code, in this workdir)
- gpu/b2.comp, gpu/b2host.c, gpu/build_b2.sh: copies of our gpu-cgp kernel and host, patched for
  the full binary basis (a gate's operation is a 4-bit truth table; the ten operations that
  depend on both operands) and several outputs (output j is read from the wire closest to
  target j). Random starts; (1+4) search per walker, 32768 walkers. The host checks every
  walker's score against a CPU reference and re-verifies a hit before writing it.
- tools/verify.py: independent check of a circuit file against the definition of the target.
- tools/b2cgp.c (CPU, size-reducing from a correct seed) and tools/mkseed.py: the first
  attempt; too weak (below).

## Controls [computed, under fate; GPU Radeon RX 9070 XT]
Published sizes reached from random starts: SUM5 11 gates in 0.3 s; SUM6 16 in 1.2 s; SUM7 19 in
7.7 s; THR^4_5 10 in 0.2 s; THR^4_6 14 in 1.4 s; THR^4_7 17 in 14.0 s. Impossible size: SUM3 with 4
gates, none in 30 s (6.6e11 candidates). About 7e9 candidates per second.
CPU tool: SUM5 12 -> 11 in 15.8 s and SUM7 20 -> 19 in 26.8 s, but SUM6 17 -> 16 NOT reached in
about 7 minutes on 12 threads; stopped.

## What the Kulikov-Pechenev-Slezkin repository holds [per review: four data files fetched by
## the coordinator's reviewer; no full list; not opened by me]
maj06_size15, th3_5_size9, th3_6_size13, th3_6_size13_new. So their sizes there: MAJ_6 15,
THR^3_5 9, THR^3_6 13 (hence THR^4_6 13 by duality).

## Misses (a miss proves nothing)
SUM6 at 15 gates: none in 600 s (4.4e12 candidates). THR^4_5 at 9: none in 300 s (4.2e12);
10 is exact there if Knuth's tables of 5-variable functions are as cited.
SUM7 at 18 gates: none in 600 s (2.2e12). THR^4_7 at 16 gates: none in 600 s (2.8e12).
THR^4_6 at 12 gates: none in 900 s (8.8e12 candidates).

## Literature (2026-12-22)
- KPS: Table 2 and its lead-in (lines 326-372 of papers/2102.12579.txt), read: "the time taken by
  improve_circuit to improve some of the known circuits"; THR^4 starts "from circuits of size
  about 5n". Asymptotic claims: size(THR^4_n) <= 3.5n + o(n).
- Goncharov-Kulikov-Levtsov (arXiv 2509.13966): sums only; Table 1 has n = 7 (19) among small n.
- Cirbo (arXiv 2412.14933): no table of threshold or MOD_3 sizes (text search).
- Knuth, TAOCP 7.1.2: NOT available to me. Secondary sources say it has exact costs for all
  functions of 4 and 5 variables; whether it lists 6-variable symmetric functions I could
  not determine (one web search).
- Kojevnikov-Kulikov-Yaroslavtsev (SAT 2009): NOT read.

## Files in this folder
Paths such as out/... above refer to the working directory where the runs were made; this folder holds the notes, the tools and cert/ (CNFs, SHA256SUMS including the proofs, drat-trim logs) where present. Large proof files and logs are not included.
