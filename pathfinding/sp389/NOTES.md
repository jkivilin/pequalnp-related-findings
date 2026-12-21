# SP389: hardness-magnification overlay for the profile chart

2026-12-21 14:07:50 UTC, Fable (AI model); reviewed by another AI model (Opus): directions and
statements correct; fill-ins and ten fixes applied 2026-12-21 14:16:52 UTC. A cited overlay; no new theorem, as expected in advance.
Every implication below is one-way: the LOWER BOUND in the hypothesis implies the separation.

## What was built
- data/profile.json: the 387 data plus 3 on-plane items and 5 table rows; 11 more table rows
  are read at build time from sp379's thresholds.yaml (not copied). Format: SCHEMA.md (v2).
- tools/chart.py, tools/chart_template.html (copies of the 387 tools as they are now,
  including the coordinator's link back to the frontier map, extended): page/profile.html,
  "17 landmarks, 16 table rows, 0 check problems". Build:
  python3 -I tools/chart.py data/profile.json out/profile.html
  ../side-project379_workdir/data/thresholds.yaml  (system Python: it has the YAML reader;
  the pnp-tools venv does not).
- Rendered in headless Chrome at 1200 px and 420 px and looked at: chart, chips and table
  legible at 1200; at 420 the chart and the table scroll sideways. One label overlap and a
  table-layout fault found in the first render were fixed.
- Nothing in side-project378_workdir, side-project387_workdir or pnp-tools was touched.

## On the plane (depth D, exponent phi)
Magnification hypotheses ask for POLYNOMIAL size, m^(1+eps); on this plane that is phi = 0.
So a strip for polynomial sizes was added below phi = 0, and the targets are drawn there.
1. [cited, OS 311-314, Theorem 2] If for some k and every depth d there is eps_d with
   (1, 1 - delta)-MCSP[n^k] (delta = n^(-k)) not in AC0_d[N^(1+eps_d)], then NP is not in NC1.
   Best proven for the family, same model [cited, OS 332-337]: for s = n^omega(1) and fixed
   delta < 1/2, not in AC0_d[N^l] for every d and l; "not good enough ... because the
   parameter s(n) is too large". Gap: in the parameter s, not in the size exponent.
2. [cited, OS 510-512, Theorem 7; T 250-256, frontier E] If for every d there is eps with
   k-Vertex-Cover, k = (log n)^C, not in AC0_d[m^(1+eps)], then NP is not in NC1; likewise
   (n - k)-Clique not in AC0[m^1.01]. Best proven: only against monotone circuits (T 256),
   an incomparable model: no gap in exponents. Barrier: locality, one oracle gate of small
   fan-in (thresholds entry E, citing T 1891-1893).
3. [cited, CKML 184-186, Theorem 3] A PROVEN curve for comparison: MCSP_N needs depth-d AC0
   size 2^Omega(N^(1/(d+2+gamma))), d > 2. Not a magnification hypothesis: magnification
   needs gap versions with small size parameters, where this bound does not apply.
Reading of the picture [by hand]: the proven bounds (parity, MCSP) sit high on the plane at
exponent about 1/D and separate nothing; the magnification targets sit at the very bottom,
barely above linear size, and would separate NP from NC1. The distance between them is not
a distance in the size exponent but in the problem's parameters, and the locality barrier
says the known lower-bound methods also prove their bounds for circuits with a few oracle
gates, which do solve the target problems at that size.

## Off the plane (table on the page)
Five new rows: Oliveira-Santhanam Theorem 1 (formulas) and Theorem 3 (MKtP, circuits);
Oliveira-Pich-Santhanam Theorem 1 (eight models, with their Theorem 2 as the proven side:
3 - eps against 3 + eps for U2-formulas, 2 - eps against 2 + eps for B2-formulas and
branching programs, at larger parameters) and Theorem 4 (Gap-MCSP, circuits);
McKay-Murray-Williams as restated in T 2776-2778. Eleven rows from thresholds.yaml:
frontiers A-D of T, Chen-Jin-Williams (two papers), Atserias-Mueller.

## Check of thresholds.yaml (the reuse)
Re-read against T today: entry A (T 158-170: A1, A3, A4) and entry E (T 250-256: E1, E3,
E4) agree with the file. Not re-read today: B, C, D, the Chen-Jin-Williams and
Atserias-Mueller entries (reviewed in project 379). Two fields of the file carry "[mem]":
the MMW entry's proven_text and the CJW entry's gap. The MMW entry is not shown (my own row
from T replaces it); for CJW the gap field is overridden on the page by its cited first
half. The file itself is unchanged.

## Not done / limits
- McKay-Murray-Williams was not obtained; its row rests on T's informal restatement.
- The arXiv API returned nothing for three queries, so 2025-26 follow-ups were NOT
  searched; the only recent work on the page is Atserias-Mueller (from 379).
- "Best proven" and "barrier" are given only where a source read here states them;
  otherwise the row says so. No proof was checked.

## After the review (2026-12-21 14:16:52 UTC)
- McKay-Murray-Williams was on disk all along (side-project346_workdir/papers/mmw_stoc19.pdf);
  I extracted its text to papers/mmw19.txt and read the lines cited: Theorem 1.4 (MMW
  241-250), the remark that N^(1+delta)-size, N^delta-depth lower bounds for exactly solving
  MCSP[2^(eps n)] suffice (261-264), the open-challenge sentence (264-267), the quoted
  Hirahara-Santhanam bound (70-73) and Theorem 1.1 (180-184, the oracle circuits). The MMW
  row now rests on the paper itself; T's restatement is the weaker form.
- Follow-ups 2025-26: a note chip from the REVIEWER's web search (Atserias-Mueller
  2604.25251, proof-theoretic; Alman-Liang 2502.19580, rigidity; Pich 2025, journal version
  of 2012.14095); none read by me; evidence label "per-review" (new in the schema).
- The polynomial-size strip is now an inset with an axis break and its own ticks m^1, m^2,
  m^3; its labels come from the data (field strip_label, with "not in" written as a
  symbol) and are no longer hard-coded; the proven bound for other s (OS 332-337) is drawn
  at the top of the inset. "size bound" corrected to "lower bound"; the reading text says
  the curves do not apply to the target parameters.
- Rows: os-thm1 (delta' in the conclusion; gap is in delta), os-thm3 (is OPS Theorem 1
  item 1), ops-thm1 (items 1, 5-8 of 8; quantifiers; Theorem 3 added to the proven side),
  mag-vc-ac0 (T Proposition 31), mag-mcsp-ac0 (barrier by analogy marked by hand, T
  2855-2856 cited for the formula version), CKML label (sup over gamma), th-AM-uniform
  (conclusion name, paper prefix), th-D (footnote on the parity-P conclusion), CJW gap
  override [per review].
- thresholds-proposed.patch: a unified diff for sp379's thresholds.yaml replacing its two
  "[mem]" fields and the bare "(370)". NOT applied by me; the coordinator applies it.
- Rendered again at 1200 and 420 px and looked at the chart and inset.
