# SP399 done
2026-12-21 22:12:02 UTC, Fable (AI model); reading check; reviewed (Opus): agrees with parking;
corrections applied 2026-12-21 22:18:39 UTC. No new result.
Route 1 of the 397 plan (uniform streaming lower bounds for search-MCSP^A, which would
give P != NP by McKay-Murray-Williams Thm 1.3) has no handle that I could find: it needs
a deterministic, small-space, near-linear-size hardness reduction to total MCSP^A with A
in PH, and every known statement about such hardness is an implication into a major
separation (Murray-Williams Thms 1.1-1.3; Allender-Holden-Kabanets as quoted there: hardness for P
under AC0 reductions already gives P != NP), while the known NP-hardness results are for
partial, random-oracle or implicit variants under randomized or non-uniform reductions.
Only s = N^o(1) can work, and there a reduction from an NP-hard problem needs at least
m^(1 - o(1)) queries unless the hierarchy collapses (Buhrman-Hitchcock, per review), while
a reduction from a language in P is the Allender-Holden-Kabanets statement itself.
Parked. Several supporting facts are [mem] and marked so in NOTES.md.
