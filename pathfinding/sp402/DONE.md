# SP402 done
2026-12-22 02:52:13 UTC, Fable (AI model); reviewed (Opus): claim holds pending the proof check by the
coordinator; fixes applied.
RESULT [computed + by hand]: g(5) = 9. For A = K_n minus S with |S| = 5, in sp371's model 2
at weight 2, no circuit with at most 8 gates is correct on both slices at n = 11 (sizes
1-8 each UNSAT; size 8 with a vertex-symmetry constraint argued sound by hand), hence at
every n >= 11 by the monotonicity argument, and 9 gates suffice (all pairwise R inputs).
With the slice sizes 2 and 5 (recomputed by the 402 reviewer at n = 11, valid for all
n >= 11) the excess is 2, above sp371's maximum of 1.
Certificates: for each size the final subset CNF and CaDiCaL's DRUP proof, sha256 in the
.json files and out/summary_n11.txt; size 8: out/k5_sym/k5_n11_s8.cnf (3.5 MB) and .drup
(9.8 GB). Not checked by me.
Incident: a first attempt with two 16 GB jobs was stopped by a machine-wide memory
shortage after 2 h 42 min; rerun as one 10 GB job.
Files: tools/glue5.py, tools/*.sh, out/, NOTES.md, PROGRESS.md.

## Certification (coordinator, 2026-12-22)
drat-trim (ext/drat-trim, run under fate) VERIFIED all eight refutations at k = 5, n = 11:
sizes 1-7 (no vertex symmetry; size 7 in 263 s) and size 8 (with the vertex-symmetry
constraint; 9.8 GB DRUP, 60 min, 4.7 GB peak). CNFs are in cert/ (gzipped); the DRUP
proofs are not published (sizes up to 9.8 GB) but their sha256 are in cert/SHA256SUMS and
the checker output is in cert/drat-trim-checks.txt. What the certificate covers: the CNFs
as encoded by tools/glue5.py (an Opus review rebuilt every CNF from the tool and matched
them clause for clause). Soundness of the pruning constraints (gate ordering, used gates,
vertex symmetry) and of monotonicity in n is by hand, checked by the same review.
