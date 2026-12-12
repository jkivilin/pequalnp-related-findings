# Raising the gate threshold to 8.57n via cubic cutwidth (working note)

Written 2026-12-13 00:03. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here with exact fractions on
small circuits (`cubic.py`, under fate); **read** = the cited web page and its site
index, fetched into `cited-page/` and read as text (statements only; no proofs
read, no code or Lean run); **from memory** = a literature fact not looked up;
"mine" marks my own remarks.

## Verdict

**The argument is correct given the cited cutwidth bound.** Everything else was
re-derived and tested. The cutwidth bound comes from an unpublished 2026
manuscript (see section 6), so the constant 8.57 is conditional on it; with the
older published bound the same argument gives about 8n (mine, from memory).

| item | verdict |
|---|---|
| (1) the coin case | **correct** (proved) |
| (2)–(3) greedy prefix, grid path, one residual mean | **correct** (proved) |
| (4) residual excess ≤ excess − (revealed) | **correct** (proved; exact on 700 cases) |
| (5) the tensor network: cycle rank = residual excess; count/2^(free coins) | **correct** (proved; exact) |
| (6) reduction to a simple cubic graph, N = 2·(cycle rank) − 2 | **correct** (proved; exact on 36 cores) |
| (6) cutwidth ≤ c₃·N + o(N), c₃ = (3/4π)·arccos(5/6) = 0.139822 | **read**: Corollary 10.2 says exactly this, deterministic time n^(2+o(1)). Unpublished manuscript; not verified by me |
| 7.14·c₃ = 0.99833 ≤ .99834 | **correct** (the coordinator's first figure was a slip, as they said) |
| (7) length ≤ n, time ≤ 2^n | **correct**, with margin 0.00167·n in the exponent; space is exponential, as the post says |

## 1. Coin case

With r ≤ u + v + b: fix ≤ u coins, let payload bits choose ≤ v more, enumerate the rest. The
subcube fixed by the first u coins has mass 2^(−u), so the conditional error is ≤ 2^(u−n) = 2^(−s) ≤ n⁻⁴; the
mean over the payload of the exact conditional means equals it, so by Markov
at most 2n⁻⁴ of the payloads round wrongly. ✓ No "likelier child" is needed here.

## 2. Greedy prefix and grid path

- Revealing multiply-used vertices in topological order with exact
  conditional probabilities is the h-tree of project 217. ✓ u steps along the
  likelier value keep mass ≥ 2^(−u): conditional error ≤ n⁻⁴.
- The next v levels have ≤ 2^v leaves; the 2^b midpoints sample them with
  discrepancy ≤ 2^(−b) each, total 2^(v−b) = 2^(−s) ≤ n⁻⁴. ✓
- The payload names one midpoint, hence one leaf at depth u + v. The average over
  payloads of that leaf's conditional acceptance probability is within 2n⁻⁴ of
  the label, so at most 4n⁻⁴ of the payloads give a value on the wrong side of
  1/2. ✓ One exact residual count per circuit suffices; this is the change from
  217, which evaluated 2^b cheap leaves.

## 3. Residual circuit

The revealed vertices are a prefix of the topological order of the splits, so
every piece below a revealed vertex is cut off from the output once its uses
are replaced by constants. The remaining coins are still independent and
uniform given the revealed values. Each use of a revealed vertex is a separate
constant leaf, so that vertex's fanout − 1 ≥ 1 disappears and no other fanout grows:
residual excess ≤ 5.57n − (u + v) = 3.57n + O(log n). ✓ (Exact, W1 and W3.)

## 4. Tensor network

A formula (all fanouts 1) gives a tree. A vertex of fanout f gets f − 1 trivalent
equality nodes and 2f − 1 edges in place of one edge, which raises E − V by f − 1. The output
pin and the leaves do not change E − V. So the cycle rank equals the excess. ✓
Wire values are determined by the coin values, so the contraction counts
accepting coin strings. ✓
- Script W2–W3 (700 random circuits with a random revealed prefix): maximum
  degree 3, cycle rank = residual excess, and the sweep's count divided by 2^(free coins)
  equals the brute-force conditional acceptance probability, as fractions.

## 5. Cubic core

Removing a vertex of degree ≤ 2 (absorbing its matrix), tracing a loop and
contracting a parallel pair preserve the value; the first keeps the cycle
rank, the other two lower it by one. What is left is empty or simple cubic,
where E = 3N/2 gives cycle rank N/2 + 1, i.e. N = 2·(cycle rank) − 2 ≤ 7.14n + O(log n). ✓ (Exact, W4: 36 nonempty
cores.)

## 6. The cited cutwidth bound (read)

- **What the page says.** "Corollary 10.2 (computing orderings and bisections).
  For graphs G with Δ(G) ≤ 3, an ordering of V(G) of cutwidth at most c₃n + o(n), and a bisection
  of G with at most c₃n + o(n) edges between its two sides, can be computed in
  deterministic time n^(2+o(1))." With c₃ = (3/4π)·arccos(5/6) ≈ 0.1398. This is what the post uses.
- **What the source is.** The site presents itself as the companion site of a
  paper "Path Decompositions of Sparse Graphs via Gaussian Sweeps and Faster
  Exponential Algorithms" by Serge Gaspers (UNSW Sydney), version of
  3 November 2026, and states: "The paper has not yet been submitted or
  published." It has an "AI methodology statement" section and says the
  maximum-degree-3 pathwidth bound (its Theorem 8.1) is proved in Lean 4.
  It is hosted on github.io under an account name resembling the author's; I
  cannot confirm who controls it. So: a recent, unreviewed manuscript whose
  statement matches the post's use. I did not read its proofs or run anything.
- **Known before (from memory, not looked up):** Fomin and Høie (2006),
  pathwidth of graphs of maximum degree 3 at most n/6 + o(n), via the
  Monien–Preis bisection bound; the page itself quotes these as the previous
  record. With 1/6 in place of c₃ the same argument needs N < 6n, i.e. residual
  excess < 3n, total excess < 5n and g < 8n, assuming those older bounds are
  constructive in polynomial time and transfer to cutwidth up to O(1) for
  degree 3 (the page says a vertex-separation ordering gives cutwidth ≤ w + 2;
  I did not check this).
- **Arithmetic.** c₃ = 0.139822; 7.14·c₃ = 0.99833; n/c₃ = 7.152n. ✓

## 7. Sweep and budget

Processing a vertex adds ≤ 3 wire bits to records indexed by the crossing wires,
applies the local factor, then sorts and merges: 2^(cutwidth + O(1))·poly(n) per vertex, entries of
polynomial bit length. Total 2^(.99834n + o(n)) < 2^n. ✓ The margin is 0.00167·n, and the o(N) term of the
cited bound is not quantified here; the page mentions a locality radius
growing like (1/8)·log₂ log₂ n, so "sufficiently large n" may be very large (mine).
The program is the b-bit payload plus a fixed routine: ≤ n bits. ✓ Unlike 217,
the space is exponential.

## Script

`cubic.py`: W1 residual excess; W2 network and cycle rank; W3 sweep against
brute force; W4 cubic cores; the constants.
