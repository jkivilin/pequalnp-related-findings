# pjscruggs's two bounds for the MA-simulator excess question: a check, and the logarithmic gap (working note)

Written 2026-12-12 07:09. Nothing was posted. **Paper arguments throughout, not machine-checked**; the
finite facts marked "script" are exact checks (`sampler.py`, `margin.py`, `rank.py`, run under
fate; output in PROGRESS.md). Notation: b Merlin bits, r coins, p = n + ⌈log₂ n⌉ pairs,
simulators with n advice bits; Q = number of oracle cells a path may read.

## Verdicts

| item | verdict |
|---|---|
| upper bound (GF(2^k) sampler, Bessel) | **correct**; every step re-derived, the sampler facts checked exactly for k ≤ 6 (script) |
| the rank bound dim V ≤ 2p·2^b | correct and, in general, not improvable (section 3) |
| lower bound, cross-length commitments | **correct as far as I can see**; each commitment checked in section 2; no repair needed |
| lower bound, budgets | hold with room: r ≥ n + log₂ n + 3 and b + r ≥ 2n + 3 log₂ n + 5 are what the count uses (script: the stated 4 and 10 work from n = 4; coefficient 3 alone fails by a constant) |
| closing the gap | **not closed.** Each log factor is located (section 4). For sampling strategies the upper bound is optimal up to log log n + O(1) bits (new, section 4) |
| using the actual verifier circuit | no better rank bound; a small circuit can defeat the sampler outside its range; what does help is a pseudorandom generator for the verifier's circuit class (section 3) |

## 1. The upper bound

Coins are (z, y), z ∈ GF(K), y ∈ {0,1}^j, K = 2^k, J = 2^j. Advice a names
S_a = {(z, first j bits of a·z)}. With ⟨f, g⟩ the mean over all KJ coins and
g_a = J·1[S_a] − 1:

1. |S_a ∩ S_a'| = K/J for a ≠ a' (z ↦ (a − a')z is a bijection and truncation is linear).
   *Correct; script.*
2. ⟨g_a, g_a⟩ = J − 1, ⟨g_a, g_a'⟩ = 0. *Correct; script (k ≤ 4 exactly).*
3. For a row f with mean μ: (sample mean over S_a) − μ = ⟨g_a, f − μ⟩. *Correct; script.*
   This identity is the step the post leaves implicit.
4. Bessel: Σ_a ⟨g_a, f − μ⟩² ≤ (J − 1)·‖f − μ‖² ≤ (J − 1)/4, and summed over an orthonormal
   basis of V, Σ_a ‖Proj_V g_a‖² ≤ dim(V)(J − 1). *Correct; script for single rows.*
5. If 9 dim(V)(J − 1) < K, some a has ‖Proj_V g_a‖ < 1/3, hence error < 1/6 on every row.
   Guess Merlin's string, accept iff the sample mean exceeds 1/2. *Correct.* YES: the good row
   has mean ≥ 2/3; NO: every row has mean ≤ 1/3.
6. dim V ≤ 2p·2^b gives b + r < 2k − log₂(18p), i.e. b + r ≤ 2n − (2C + 1) log₂ n − O(1).
   *Correct.*

Remarks. (a) The conclusion is stronger than unbounded excess: a full simulation at **every**
length, for every paired MA language with such a verifier. (b) The sample points are not
pairwise independent (a·z' is a function of a·z), so Chebyshev plus a union bound is not
available; Bessel is the right tool, and it is why the condition involves b + r and not b
alone. (c) The machine needs an irreducible polynomial of degree k; searching for one fits in
the time budget (or use a deterministic construction), so no extra advice is needed.

## 2. The lower bound: the cross-length commitments

The construction as I read it. Cells are (length m, paired input x, Merlin string π, coin ρ).
Stages m = n₀, n₀ + 1, …; below n₀ a fixed finite table obeying the promise. Stage m:
(i) for every code of length d < ⌈log₂ m⌉, advice a ∈ {0,1}^m and paired x, if some extension
of the current partial oracle has an accepting path within the cutoff, fix the answers of one
such path; after each path, any row that has reached 2^r/6 fixed cells is completed with
zeros; (ii) choose an orientation not covered by any entry (Kraft); (iii) in one live row of
each YES put ones on all unassigned cells; (iv) set all remaining length-m cells to zero.

| commitment | check |
|---|---|
| a refused entry stays rejecting | yes: no extension of the partial oracle at that moment has an accepting path, and everything later is an extension |
| a granted entry stays accepting | yes: its queried cells are fixed |
| the panel answers are fixed before the orientation is chosen | yes: (i) precedes (ii), and (iii), (iv) only assign unfixed cells. This is what makes the Kraft count legitimate |
| queries into **future** lengths m' > m | they fix cells of rows that do not "exist" yet. Such a row is completed with zeros as soon as it reaches 2^r(m')/6 fixed cells, so it gets one overshoot of at most one path, ≤ Q(m) ≤ Q(m'). Its ones stay ≤ 2^r/6 + Q(m') ≤ 2^r/3. *Holds* given Q(m') ≤ 2^r(m')/6 |
| queries into **past** lengths | all cells of lengths < m are fixed after their own stage (step iv), so later paths only read them. *Holds*; this needs every length ≥ n₀ to be a stage, which it is |
| density ≤ 1/3 for every NO row, at every length | ones in a row are either path-fixed (bounded as above) or added in step (iii), which only touches the YES rows. *Holds* |
| a YES row with density ≥ 2/3 | a live row has fewer than 2^r/6 fixed cells, so at least 5/6 of it becomes ones. *Holds* |
| every input keeps a live row (the supply) | a row dies only after 2^r/6 fixed cells, so the dead rows of one input number at most charged(m)/(2^r/6), where charged(m) counts all path cells from stages ≤ m, **including** those sent ahead from earlier stages. charged(m) ≈ 3·m³·4^m (script), so 2^(b+r) > 18·m³·4^m suffices. *Holds*; so every orientation is realisable in step (ii) |
| "a fixed finite prefix" | lengths < n₀ are a finite table; the statement is about large n. *Fine.* Script: with the post's margins n₀ = 4 works |
| membership in MA^A, and BPP^A for b = 0 | the verifier is one oracle query V^A(x, π, ρ) = A(|x|, x, π, ρ); b, r polynomial; the promise holds at every length (stages and prefix); unpaired inputs have all-zero rows. *Holds.* For b = 0 each input has one row and it never dies, because the total charge is below 2^r/6 |
| codes of length ≥ ⌈log₂ m⌉ at stage m | their excess is at most ⌈log₂ m⌉ ≤ their length. *Holds* |
| the 2^(2n) clock variant | with Q = 2^(2n): r ≥ 2n + O(1) and b + r ≥ 3n + O(log n). *Consistent* with the general count below |

I found no failing step. One thing to state explicitly in the write-up: "consistent accepting
path" must mean consistent with the cells fixed so far (including zero-completed rows), over
all extensions; then the final oracle is one of those extensions.

Simplification that removes one log (my suggestion): a code of length d need not be handled
from stage 2^d on. Handle, at stage m, only the codes of length < g(m) for any unbounded
nondecreasing g. Every machine is still handled from some stage on, which is all that
"bounded excess at all large n" needs, and the number of codes per stage drops from about m to
2^g(m).

## 3. Using the actual verifier circuit

- **No better rank bound from circuit size.** `rank.py`: V(π, ρ) = [⟨π, ρ₁…ρ_b⟩ = 1 mod 2 and
  ρ_{b+1} = ρ_{b+2} = 0] has O(b) gates, every row has density ≤ 1/8 (a legal NO row), and the
  centered rows have rank 2^b − 1 (exact, b ≤ 5). So dim V = Θ(2^b) per input for trivial
  circuits; rank is not a structural parameter that small circuits control.
- **A small circuit defeats the sampler outside its range.** With b ≥ k, let a NO input's
  verifier accept exactly when ρ ∈ S_π (a field multiplication). Each row has density 1/J, yet
  under advice a the proof π = a has sample mean 1. So for b ≥ k the GF sampler fails on a
  polynomial-size verifier, and "the verifier is a circuit" does not rescue it. The same works
  against any sample family whose membership test is polynomial time.
- **What a successful use of the circuit looks like (my reading).** The useful structural
  parameter is not rank but pseudorandomness: if the map ρ ↦ V(x, π, ρ) lies in a class with an
  unconditional generator of seed length below n, enumerate seeds instead of sampling. For
  constant-depth verifiers (Nisan's generator, polylogarithmic seed) and for read-once
  small-space use of the coins (Nisan's space generator) this gives a full simulation with no
  advice and no limit on b + r. These are standard results quoted from memory, not rechecked.
  For general circuits such a generator is the hardness assumption itself, and by project
  111's equivalence any method covering all polynomial-size verifiers proves NEXP ⊄ P/poly.
- **Obstruction.** Black-box use of the verifier is ruled out beyond b + r ≈ 2n by the oracle
  construction above (and by Heller's oracle, project 111). I do not have a white-box
  obstruction; an algebrization statement is plausible and unchecked.

## 4. The logarithmic gap

General form of the two bounds, with α advice bits used to name the sample and Q cells per path:

- sampling works when  **b + r < α + log₂ Q − log₂(18p)**  (and r ≤ α + log₂ Q);
- the oracle construction works when  **r ≥ log₂ Q + 3**  and
  **b + r ≥ n + log₂ Q + log₂(2p) + log₂(#codes) + 5**.

Where each log comes from:

| term | side | source | necessary? |
|---|---|---|---|
| 2C log₂ n | upper | k = n − C log n: polynomial cost of evaluating the verifier within a strict O(2^n) clock; it enters twice (advice bits and sample size) | an artifact of the clock; it vanishes if time is counted in oracle cells |
| log₂(18p) | upper | union over the 2p inputs' rows, and the constant 9 | **yes for sampling**, see below |
| log₂ n in r ≥ n + … | lower | the cutoff Q = n·2^n | disappears with Q = O(2^n) |
| log₂ n | lower | cutoff again, inside the charge | same |
| log₂(#codes) ≤ log₂ n | lower | all codes shorter than log n are handled at once | **no**: any unbounded number of codes per stage suffices (section 2) |
| log₂(2p) | lower | each entry is granted up to 2p paths, all charged against one input's rows | I do not know. Tolerating e exhausted inputs raises the excess bound by e, so only O(1) can be gained this way |

**The upper bound is optimal for sampling (new; paper argument).** Take any family of 2^k
sample sets of size K, with the rule "guess Merlin, accept iff the sample mean exceeds 1/2".
A 2/3-dense row can be zero on any t = ⌊2^r/(3K)⌋ of the sets, so one YES input can make t
advice strings reject it. If p·t ≥ 2^k, i.e. **r ≥ 2k − log₂ p + 2**, every advice string
rejects some YES, already for b = 0. Bessel succeeds for r < 2k − log₂ p − log₂ 18. So for
BPP the sampler's threshold is 2k − log₂ p up to an additive constant below 6 bits. For
general b the same idea with NO inputs (each advice string must be fooled on about log n NO
inputs) gives failure for b + r ≥ 2k − log₂ p + log₂ log₂ n + O(1). The log₂ p on the upper side
is therefore forced for any strategy of this shape.

**What is left.** With matched models (Q = 2^n cells, the simplification of section 2):
sampling up to b + r ≈ 2n − log₂ n, bounded excess from b + r ≈ 2n + log₂ n. I cannot close this
window of about 2 log₂ n. Closing it needs either a simulator that is not a fixed-sample
majority (adaptive or genuinely nondeterministic use of the cells), or an adversary that does
not charge all 2p paths of an entry against a single input.

## 5. Scripts

- `sampler.py`: for k = 2 … 6 and j = 1 … k, exact: intersections K/J; Gram matrix (k ≤ 4);
  the sample-error identity; Bessel for 20 random rows each.
- `margin.py`: exact charge count and the two budget inequalities for 4 ≤ m ≤ 400.
- `rank.py`: exact rational rank of the centered rows of the example verifier, b ≤ 5.

## Files

`DONE.md`, `PROGRESS.md`, the three scripts, and the two given files.
