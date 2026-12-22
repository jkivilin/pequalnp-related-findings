# SP410: literature lookout against the reopen conditions of the map (Discussion #222759)

2026-12-22 04:51:04 UTC, Fable (AI model). Reviewed by another AI model (Opus), which read
all 12 pages of Andrades: "nothing meets" stands; both partials are downgraded to
technique notes; corrections applied 2026-12-22 04:55:49 UTC (first version: LOOKOUT-v1.md).
RESULT IN ONE LINE: nothing found MEETS a reopen condition, and after review nothing is
even a partial: the two candidates of the first version are technique notes. Coverage
is limited (see below).

## What was checked, and when
- arXiv cs.CC monthly listings July-December 2026: 1,386 titles, fetched 2026-12-22 at
  06:47-06:49 local; filtered by keywords (199 hits), 23 abstracts read.
- ECCC: NOT checked; the site served its maintenance page (06:46 local, same day).
- arXiv cs.LO, math.CO, cs.AI, cs.LG, cs.DM: NOT scanned as listings; only reached
  through the four web searches below. The review found one paper this missed (Zhou-Li,
  below), so the limit is real.
- Web searches (standard mode), 2026-12-22: non-solvable word problems vs threshold
  circuits; MCSP / AC0 with parity gates / locality barrier; Krajicek's Problem 4.4;
  slices, bands and negation-limited CLIQUE.
- dl/litsearch-crypto/REPORT.md and dl/litsearch-pvsnp-crypto/REPORT.md (2026-12-12):
  grepped for our keywords; one relevant line (Hirahara-Ilango FOCS 2025, already in
  our notes). Nothing new for the reopen conditions.
"Read" below: A = abstract only; I = abstract and introduction; S = search summary only.

## Table
| Item | Reopen condition | Status | Refereed | AI-assisted | Read |
|---|---|---|---|---|---|
| Andrades, arXiv 2611.41792 (30 Nov 2026): polynomial-size circuits for CLIQUE(n, n/2) need (1/2) log n - log log n - O(1) NOT gates | negation-limited technique that is neither subcube-fibre nor via correlation | no (technique note): it IS via correlation, and its kill is met [per review] | no | proof: no, by the author's declaration; the stronger claims (1 - o(1)) log n and (2 - o(1)) log n: LLM-produced, unpublished | I |
| Kardes, arXiv 2612.00464 (already ours, sp348/369): CLIQUE on m vertices, log m - (4 + eps) log log m NOT gates | same | known to us; subcube-fibre by our reading | no | not stated in what we read | (earlier) |
| Riazanov-Sofronova-Sokolov, "Lower Bounds Beyond DNF of Parities", ITCS 2026 (ECCC TR25-024) | an argument that charges a wide XOR gate (sp394) | no (technique note) [per review]; and it is ECCC TR25-024, from 2025, outside the window | yes (ITCS) | not stated | I (partly) |
| Korten, arXiv 2609.38677: top-down proof of the parity bound at every depth | same family of technique; no XOR gates | no (technique note) | no | not stated | A |
| Kardes-Rossman, arXiv 2609.01759: top-down "Chopping Game", with a k-local variant | localization / wide XOR | no (technique note) | no | not stated | A |
| Loff-Sherif-Talebanfard-Ugazio, arXiv 2606.12631: unconditional natural-proofs barrier for AC0-natural proofs | none: a further obstacle for constant-depth bounds | no | no | not stated | A |
| Tomar, arXiv 2612.00720 (150 pp.): inner product against MOD_m of restricted threshold gates etc.; parts assume an OpenAI preprint | non-abelian tools separating solvable from non-solvable | no: the hard function is inner product, the abelian / nilpotent side of sp404 | no | rests partly on an AI-lab preprint | A |
| Torus-polynomial papers (arXiv 2607.10236, 2607.12346, 2610.19174, 2611.32163) | parity cap / Chen-Tell | no: they concern MAJORITY or AND against ACC0 / CC0 | 2607.12346's predecessor ITCS 2026; others no | 2610.19174: yes (found and formalized with an LLM, per abstract) | A |
| Qian, arXiv 2611.05136: pseudorandomness computable in TC0 from lattice assumptions | none: bears on the natural-proofs obstacle for TC0 | no | no | not stated | A |
| Uezato-Sonoda, arXiv 2612.06123 (Lean): every unsatisfiable 3-CNF has TC0-Frege and Frege refutations of size 2^o(n) | local evaluation / Frege side items | no: a new ceiling, not a lower bound | no | Lean-formalized; AI use not stated | A |
| Riis, arXiv 2611.07280: linear degree bounds for Nullstellensatz / polynomial calculus on uniform consequences | PC degree near n/2 (sp407 route 2) | no: linear in the universe size, not n/2 - o(n) in the number of variables, as far as the abstract says | no | Lean records; AI use not stated | A |
| Arteche et al., arXiv 2611.08305 (FOCS 2026); Arteche, arXiv 2612.22676 | proof-complexity side items | no | first: yes | not stated | A |
| Krajicek, arXiv 2609.35927; Conneryd, arXiv 2610.40397 (ours, sp398/407) | Krajicek's hypothesis; PC degree | no new progress found on Problem 4.4 | no | Conneryd: yes | (earlier) + S |
| Sheshadri, arXiv 2608.07611; Cavalar et al., arXiv 2611.23109 (FOCS 2026): derandomized robust sunflowers | band lower bounds (the 2^(sqrt D) seed, sp408) | no: could sharpen a seed bound, not a band construction | second: yes | not stated | A |
| Grochow-Kardes-Levet, arXiv 2608.26257; Volk, arXiv 2607.05944; Wu-Wang, arXiv 2611.02560 | none of ours | no | no | Wu-Wang builds on AI-lab results | A |
| Zhou-Li, "ScaleShift", arXiv 2612.00239 (cs.AI, 30 Nov 2026) [per review; not seen by me]: TC0 wire bounds for parity with base 2 | parity cap | no: a parity bound cannot beat the parity cap | no | unknown | - |
| Zenodo "Starflower Inheritance" (Mar 2026) | negation-limited | not assessed | no | unknown | S |
Conditions with NO candidate at all: every one of them (a band upper bound without
enumerating dropped sets; a negation-limited technique that is neither subcube-fibre
nor via correlation; a tool separating solvable from non-solvable monoids; anything
beating the parity cap for Chen-Tell's Open Problem 49; formula-to-circuit transfer at
small size parameter; Krajicek-hypothesis progress).

## Technique note: Andrades [my reading: lines 1-215; the rest per review]
What it says [cited]: Theorem 1.1: "Any circuit computing CLIQUE(n, floor(n/2)) using at
most (1/2) log n - log log n - omega(1) negations has super-polynomial size." Method: Amano-
Maruoka's Theorem 3.2 (2^(t+1) - 1 monotone functions of monotone size <= Size_t f whose
edge boundaries cover the boundary of f), a telescoping argument over a chain of m
clique / Turan sizes giving t >= log m - O(1), and Rao's monotone matching bound. Its
"AI declaration" says the author's proof used no LLM and that an LLM then produced
(1 - o(1)) log n and (2 - o(1)) log n versions, exposition promised.
Why it is NOT a reopening [per review, by the reviewer's hand; I had it wrong]:
- It is a correlation argument. Lemma 3.1 and Claim 3.2 give small monotone functions
  advantage at most 1/m between cliques and Turan graphs; averaging over the
  Amano-Maruoka cover gives 1 <= (2^(t+1) - 1) 2/m. That is Rossman's transfer factor on a
  non-uniform distribution, the caveat sp408 recorded.
- Cap of this telescoping: the chain has at most n/2 steps, so t tops out near
  log n = (1/2) log N; the claimed (2 - o(1)) log n would need something beyond this chain.
- The kill criterion I proposed is already met: inverting Theorem 6.1 gives
  Size_t >= 2^(Omega(sqrt n / 2^t)), below sp369's fibre ceiling of about 2^(n^2 / 2^(t+1))
  (D = N / 2^t) at every t.
My first version said the unpublished claim would be "within o(log N) of Fischer's
bound"; that overstated it: the lower-order terms are what matter (sp348 Section 4;
Andrades Section 7 [per review]).
Kept: a WATCH for the promised exposition of the (2 - o(1)) log n proof. No first step.

## Technique note: bottom XOR gates [my reading: abstract and parts of the introduction;
## the rest per review]
Riazanov-Sofronova-Sokolov prove top-down lower bounds for a subclass of AC0[2]
containing DNF of XORs and depth-3 AC0, for the middle slice function, inner product
and affine dispersers. Why it is NOT a reopening [per review]:
- the middle-slice and disperser proofs are restriction-free, but the inner-product
  proof (their Theorem 19) uses restrictions;
- parities are not charged as wide gates: each branch is rotated by a full-rank affine
  map; sp394's shapes beyond depth-3 OR of CNF of XOR (sharing, the gate measure) are not
  covered;
- MCSP[n^c, 2n^c] is constant 0 on a random affine subspace of codimension about
  s polylog = polylog N (it misses all 2^(O~(s)) YES tables), so the disperser theorem
  cannot apply;
- the paper is from 2025 (ECCC TR25-024).
No first step.
