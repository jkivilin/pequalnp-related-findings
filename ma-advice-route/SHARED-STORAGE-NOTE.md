# Row-local threshold and the cross-row storage set J (working note)

Written 2026-12-12 13:13. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **exact** = integer arithmetic computed here (`storage.py`, under
fate); **paper** = their argument re-derived on top of note 145; **unsure** = not settled.

## Verdicts

| item | verdict |
|---|---|
| (a) claim 1: log₂ λ = r − 3a − 6s − 5, rows hidden once M > (Q + 1)/log₂ λ | **correct** (arithmetic exact): 2HλK = B/4 exactly, and the ratio to the prefix-search bound Q/r is r/(r − 3a − 6s − 5) = 1 + O(n^(−3)) |
| the hereditary inequality applies with these parameters | yes; note 145's argument does not depend on the parameters beyond the two hypotheses |
| (b) claim 2: K ≤ 2^(r/3); J of size ≤ (Q + 1)/⌊r/2⌋; any i outside J can be made dense; a successful run sees more than h positives, the first h + 1 in J | **correct** (paper; arithmetic exact) |
| the corollary with D·|J| < M | correct |
| (c) can J be ruled out as shared storage? | **not for this adversary: its own yes-rule fills J on request** (proved). An explicit preprocessor and cross-row solver make every eligible row solvable for M up to 2^(3a)/poly(n), against the adversary exactly as defined |
| can a scheme force the storage for every oracle? | no: against an adversary that answers "no" to the storage queries the scheme gets nothing, and "no" is consistent. Whether some adversary defeats all cross-row schemes below 3n³ is **unsure**; section 3 says what such an adversary must do and where the cost may come back |

## 1. (a) Claim 1

With H = 2^(3a), K = 2^(2s+2), B = 2^(r−4s): log₂(2HλK) = 1 + 3a + (r − 3a − 6s − 5) + 2s + 2 = r − 4s − 2. So
2HλK = B/4 and H + K + 2HλK ≤ B. The hypothesis M·log₂ λ > b + 1 reads M > (Q + 1)/(r − 3a − 6s − 5).
Prefix search serves M ≤ Q/r rows. The ratio is 1.0074 at n = 8, 1.0008 at n = 16, 1.0001 at
n = 32 (script A1). Lists of 2^(2s+2) columns are all zero-answer probes and outputs of all
programs of ≤ s bits in 2^s steps, i.e. unrestricted row-local decision trees without extra
feedback. **Correct.** (λ = 2 from note 145 trades rows for feedback, as they say.)

## 2. (b) Claim 2

- **The lists do not depend on the oracle.** For each record the simulation runs every
  target and program with zero answers on fresh cells except at up to h chosen times, where
  it answers one. This enumerates every run that meets at most h positives, wherever the
  positives really are. L(z, j) collects the cells of row j so probed or output. So the
  potential of note 145 applies verbatim, and since lists are indexed by the row in which
  the cell lies, fresh cells of one row still change only that row's hit status.
- **Size.** log₂ K ≤ ⌈5a/2⌉ + s + 1 + (h + 1)(s + 1), about n⁶/4, below r/3 (script A2); and
  2HλK ≤ B with log₂ λ = ⌊r/2⌋.
- **J.** W(S) ≤ 2^(b+1) bounds the number of rows hit under the actual record by
  (b + 1)/log₂ λ. A row i outside J has no committed positive in its list and can be filled
  as in note 145.
- **The first h + 1 positives.** A real run that meets at most h positives is one of the
  simulated runs (take its true positive times). Every cell it probes or outputs is then in
  the list of that cell's row. If such a cell is positive: it is not in row i (list
  excluded, and i ∉ J), so it is a committed positive in a row hit under the actual record,
  i.e. in J. For a run with more positives apply this to its first h, and note that the
  address of the next probe is fixed before its answer, so that cell is in the union too.
  Hence the first h + 1 positives lie in J, and a run that outputs before meeting h + 1
  positives outputs a zero. **Correct.** J is defined before i is chosen.
- **Corollary.** If each row is on the zero paths of at most D targets, at most D·|J| targets
  ever probe J first; another target never meets a positive. Correct.

## 3. (c) J as shared storage

**The adversary writes J itself** (proved). Its rule is: answer yes whenever some accepting
path is consistent and legal, and freeze it. So the preprocessor can make it commit any
pattern of positives that is legal. A pattern that many solvers probe under all records is
illegal (one such cell makes a row hit for every record, multiplying W by λ). A pattern
whose position depends on the record is legal. Concretely, for M = 2^⌈5a/2⌉ and the
parameters of claim 2:
- *Header.* The first r answers σ of the record, read as an element of GF(2^r) (if σ = 0 use 1).
- *Storage cells.* Fix a row j₀. Bit t of a column x_i for row i is stored at column
  σ·v(i, t, β) of row j₀, positive for β = x_(i,t) and zero for the other value, where v packs
  (i, t, β) into r bits (it needs ⌈5a/2⌉ + log₂ r + 1 bits).
- *Preprocessor.* After the header, for blocks of m = 2^a/(2r + 1) rows it asks: "for every
  row i of the block there is x_i with (i, x_i) positive and the 2r storage cells of i as
  prescribed". One path, m(2r + 1) ≤ 2^a probes.
- *Legality* (script A3). A given storage cell is probed under a fraction M·2r/2^r of the
  headers, so its load is below 2^b/(Hλ) by a wide margin; once row j₀ counts as hit for the
  records with header σ, further storage cells change nothing. The cells (i, x_i) can be
  chosen with small load. So a legal accepting path exists and **the rule answers yes**.
- *Solver.* Reads σ (r record bits), probes the 2r storage cells of its row, decodes x_i,
  outputs it. It meets r > h positives, all in row j₀ ∈ J, in agreement with claim 2.
- *Outcome.* 2^(2a) queries cover 2^(3a)/(2r + 1) rows, more than M. Every row i then has a
  committed positive that its solver finds. A row outside J is exactly a row whose list
  does not contain x_i, and x_i is output only after r positives, so it is not in the list.
  Whichever row the adversary makes dense, its solver outputs a positive.
So for this adversary the answer to "can J be ruled out as shared storage" is no, and the
row-local barrier at 2n³ does not extend to cross-row solvers by this construction, for any
M up to 2^(3a)/poly(n).

**It is not a scheme for arbitrary oracles** (proved). An adversary that answers "no" to the
block queries is consistent: the final oracle simply has no storage cells set, and one
dense row. Nothing true about "one dense row, the rest sparse" forces a pattern linking two
rows; the queries that are forced are those satisfiable inside one dense row, and the
adversary can satisfy them inside a decoy row of its own choice. The oracle is read-only
for the preprocessor in exactly this sense.

**What a cross-row adversary has to do** (my reading; unsure).
- It must refuse paths whose new positives lie in more than one row. But "no" then has to
  stay true, so later commitments must never complete a refused pattern. When a later
  single-row commitment would leave a refused path with all its missing positives in one
  row, the adversary has to kill that path with a committed zero (or pick another cell).
- A query's refused paths can be many, and one later commitment can bring many of them to
  that state at once: for "∃x: (1, x) = 1 and (2, g(x)) = 1" with g constant, one cell of row 2
  forces all of row 1 to zero, and row 1 is lost as a candidate.
- If a query with paths of 2^a probes can cost 2^a candidate rows in this way, the count of
  lost rows returns to Q·T = 2^(3a), and the cross-row threshold would be 3n³ after all. I
  could neither prove that nor design an adversary that keeps the loss at 2^(2a).
- Information does not decide it: the committed set can hold up to H·r = 2^(3a)·n⁶ bits,
  far more than the b = 2^(2a) record bits. What matters is who chooses those bits.

## Script

`storage.py`: A1, A2 the arithmetic of the two claims; A3 the storage scheme's parameters.

## Coordinator's remark (2026-12-12 13:40)

`storage.py` was rerun and matches. The storage scheme of section 3 was rechecked by hand:
- **Legality:** the increment is (λ−1)·M·2r/2^r per cell against 2^b/H.
- **σ = 0** is handled by mapping it to 1.
- **The cells (i, x_i)** are chosen outside the low-weight outputs that simulated runs with ≤ h positives can produce, so they are in no list.
- **The dense row** keeps its committed positive and the zeros in row j₀.

The scheme defeats this adversary only. It says nothing about the threshold for cross-row solvers against every adversary.
