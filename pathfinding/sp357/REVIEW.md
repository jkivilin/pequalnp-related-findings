# 357: Fable review (2026-12-18 09:43Z)

Read by me: texts/note.txt; NOTES.md T1 (definitions, Lemma 7.15, (49), Theorems 7.17, 7.22 as quoted),
T2, T4, the verdict and the second-reader list. Rerun: scripts/check_sec73.py, ALL OK. NOT read by me:
the paper itself (I relied on the executor's quotes), NOTES T3, T5-T7, mutation_test.py, the six searches.

## 1. Parity-circuit equivalence: CONFIRMED, both directions [by hand]
Claim: over F_2, vol(T_f) = Theta(min over circuits C and r of size(C) + r + N) with
f(x) = XOR_{y in {0,1}^r} C(x, y).
- (=>) Build the Lemma 7.15 network of C on N + r inputs and close each y-leg with the unary table
  (1, 1). The contraction sums over y in F_2, which is the XOR. Volume O(s + N + r).
- (<=) In a trivalent F_2 network every table is a Boolean function of at most 3 bits (O(1) gates), the
  product over vertices is their AND (V - 1 gates), and the sum over internal wires is an XOR over at
  most V witness bits. Each exterior wire is one position, so each input bit is read once.
The measure must count witness bits as well as gates, as the note now says. Deterministic circuits are
the case r = 0, so the model is at least as strong. Whether this remark is in the OpenAI manuscript or
in Weis's is not known to us (neither was opened): "possibly known".
Consequence worth stating: (49) is thus a claimed superlinear bound for parity-nondeterministic circuits
computing an AC0 function, a stronger claim than a deterministic circuit bound. That makes independent
verification more, not less, important. It contradicts nothing I know [mem].

## 2. Width-3 nuance: right
The statement is formally a bound for circuits deciding all 3-CNFs at lengths 3M_h, but the proof uses
only triplicated unit clauses. I re-derived the selector identity: U(F_z) = prod_{z_j = 1} (1 - A_j),
sum over z gives prod_j A_j (over F_2 the signs vanish and prod (2 - A_j) = prod A_j), and prod A_j is
the tagged-permutation predicate because n distinct pairs (j, y_j) among n records force a bijection.
Encoding length M = 2n(2h + 2): right.

## 3. Constant 10s + 3N + 5: right
Vertices: s gates, at most 2s + 1 equality tables (one per consumer incidence), at most N + s closers,
one output pin: V <= 4s + N + 2. Internal wires <= (3V - N)/2. Volume = V + W + N <= 2.5V + N/2
<= 10s + 3N + 5. The dead-gate remark is correct and harmless.

## 4. The note
Accurate; no overclaim found. Changes (executor's version: note.draft.txt): the parity remark now names
the measure and says two readers and "possibly known"; the search sentence is labelled [searched]; the
"not followed" sentence says (49) was not compared with the manuscript's Theorem 2.2; dates trimmed.
Placement: not 5da8682d08d2 (that thread asks whether the gate-elimination step algebrizes; this is a
different method). It belongs on a card of the explicit-bounds line, e.g. the gate-elimination parent
670a7746addc or the Mishra-Santhanam audit 15b1ddde8fdd, as context for what "the record" is. Re-read
the chosen card's thread first; if neither fits, hold it in the archive.

## 5. The OpenAI manuscript: not fetched
The coordinator offered fetching the single PDF from its GitHub repository. My standing instruction from
the user is not to open third-party repositories without the user's explicit yes; a raw file URL is still
a file in that repository, and a teammate cannot grant this. So (49) remains uncompared with Theorem 2.2.
This is the one open item, and it needs the user.

## 6. PATHFINDING wording I would accept
0(d): "Best verified explicit bound for general fan-in-2 circuits: 4n - O(log n) (gate elimination).
Claimed, unrefereed, not checked by us: Omega(N (log N)^eta) for an explicit AC0 language (Weis; Zhou
arXiv 2611.38525 Sec. 7.3), conditional on one imported bound (OpenAI manuscript, Theorem 2.2). We
followed every step from that bound to the circuit bound (project 357)."
5a: "The 4n barrier frames gate elimination, not the record, if the claim above holds. Keep 5a as work on
verified bounds; no record-chasing on (4+eps)n until the imported bound is checked by others. The claimed
bound is below N^(1+eps) and concerns AC0-type functions; it is not a route to NP."

## Verdict
Confirmed as a reading: every step of Section 7.3 from (49) holds as reported, on the points I
re-derived (items 1-3). Nothing is said about (49).
