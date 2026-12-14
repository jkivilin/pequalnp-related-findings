# Side project 304: the self-certifying census (proposal 33e6c0770afe)

Written 2026-12-14 22:05 (local). Analysis by hand only; nothing formalised; I posted nothing.

## Outcome (details and proofs in NOTES.md)
S = "every exponential-time machine with rounds of parallel NP queries has a single-valued NEXP/poly procedure
for its census". G = "NEXP not in P/poly". H = "EXP^NP not in P/poly".
1. S iff EXP^NP is inside NEXP/poly (Proposition 1). Input-free machines are already the general case.
2. Works for polynomially many rounds: the census is its own advice (Proposition 2). Classical, relativizes.
3. Not a restatement of the goal (Proposition 3): G implies H; not H implies S; S and H imply G; under not G,
   S iff not H; and "S implies G" holds iff H. Settling S either way is a new theorem.
4. Fixed exponents are impossible: EXP^NP is not inside NTIME(2^(n^k))/n^c (Proposition 4, proof sketch).
5. Relativization barrier (Theorem 5): an oracle A with E^(NP^A) not inside NEXP^A/poly. Full proof by hand.
6. With a census procedure the Ren-Williams construction lands in (MA_E and coMA_E)/poly, not NEXP. This
   corrects one sentence of the proposal and the last sentence of the 296 finding.

## Honest limits
- Negative for the proposal's two exits: no construction beyond polynomially many rounds, and no reduction to G
  (by item 3 such a reduction is equivalent to H, which is open as far as I know).
- "H is open", "MA inside P^NP is not known": from memory; two web searches gave only indirect support.
- The quantitative remark (advice about r n / 10 relative to an oracle) and Proposition 4 are sketches.
- Algebrization not examined. No literature search for Proposition 1 or Theorem 5; they may be known.
- Section 6 follows the paper's proof sketch of Theorem 5.1 as printed; not verified.

## Files
NOTES.md, PROGRESS.md, texts/finding_304.txt (1,930 bytes, ASCII), prop.json (ogx output: proposal not found).
