# Side project 281: results (cards 43e51eb39810, 5cfe17ebbb6e, 3bf335688abd)

Workdir: ~/sources/pequalnp/side-project281_workdir. Times in PROGRESS.md come from `date -u`; entries before
the coordinator's correction are relabelled. Nothing was posted, no git, no og writes, no third-party code run.

## Ranked results

### 1. 43e51eb39810: constant-tolerance local decoder for the card's q (paper proof + simulation). Answer: yes.
Theorem. n >= 2, q = 2^m >= n+2 (covers the card's least power of two above n+1), any F2-linear l with l(1) = 1.
If at most 1/512 of the 2q^n positions of a codeword or its complement are changed, then every y_b is recovered
with probability >= 7/8 using O(n q^3 log n) queries, poly(n) time. For q >= 2n a one-level version uses O(n q^2 log n).
- Proof: c43e/proof.txt. Steps: (i) axis lines carry first-order Reed-Muller words whose slope is the field value
  G_s = dF/dw_s (complement-invariant); (ii) telescoping y_b = l(F(p)) + sum_s l((b_s+p_s) G_s(c_s)); (iii) G_s at
  ANY point by an outer line moving half of the other coordinates and inner lines moving the other half (degrees
  <= (q-2)/2, Reed-Solomon radius >= q/4 - 1, every bottom axis line uniform), Markov twice: round failure < 64 delta';
  Hoeffding over O(log n) rounds, union over n steps.
- Reviewer's sketch checked, one change: the reviewer moved only the b-coordinates and relied on p being random; p is
  shared by all rounds, so per-round success would not be independent. Moving halves of all other coordinates makes
  Lemma 3 hold for every c, which fixes this. Frobenius-orbit idea dropped (no redundancy, as the reviewer noted).
- Simulation (sanity check, not proof): c43e/axisdec2.py (two-level), c43e/axisdec.py (one-level), log c43e/sim_n6q8.txt.
  Exact codewords, n=6 q=8 (tight case), n=5 q=8, n=4 q=16; attacks: random, whole axis lines set to a wrong
  derivative (spread, or all in one direction), points with most Boolean coordinates, axis slices. At 0.05 error in
  each half: 29-30/30 (n=6) and 19-20/20 (others) in every attack.
  Run: `python3 -I axisdec2.py n m delta attack trials seed` (attack in random|lines|lines1|boolean|slice).
- Constants are not optimized (1/512 is far below what the simulation tolerates). Literature: one web search for
  axis-line/derivative decoding of binary-trace multilinear codes found nothing matching; not claimed as new in general
  (it is a standard self-correction pattern applied to this code).

### 2. 5cfe17ebbb6e: best constant of the drift lemma `reward` is in [0.4288, 0.43063] (Lean + exact rationals).
- Lean: c5cfe/lean/Reward1024.lean (782 lines, sha256 d46688982581d45c11669cec549c14f05c15fb96859f264ed23245400508ef32).
  `SP281R.reward_strong`: hypotheses of `reward` verbatim, conclusion 4288/10000 <= sum; `SP281R.reward` (0.363,
  verbatim statement) is a corollary. Axioms propext, Classical.choice, Quot.sound; no sorry/native_decide.
  Compile: `cd ~/sources/pequalnp/pequalnp-proofs/lean && fate run --mem 10G --name sp281 -- $HOME/.elan/bin/lake env lean <abs path>/Reward1024.lean`
  440 s, maxrss 8.6 GB (log c5cfe/lean/Reward1024.log: only deprecation warnings).
  Smaller: Reward256.lean (0.423, 28 s, sha256 205a48f8...), Test64.lean (0.4).
- Method: step certificate with cells of width 1/H including negative cells (the old 0.3718 file had one negative cell
  of width 1/32: that was the gap). Generator c5cfe/gen2.py (exact integers, asserts the Lean checks, writes
  cert_H<H>.json), c5cfe/gen_lean.py (writes the Lean file; generic lemmas in lean/generic.lean.part; rows chunked
  64 per declaration because kernel memory is per declaration). H=2048 (0.4298) was generated but its compile was
  stopped on the reviewer's advice (scratch/).
- Upper bound: c5cfe/limit_policy.py (limit adversary, value 4377849930047/10166233319424 = 0.4306265) and
  c5cfe/adversary.py (finite instance, 22 paths, eps = 2^-30, all hypotheses checked in exact rationals, reward
  0.430626545). So no constant above 0.43063 is provable.
- Effect on the card: none (application needs c > 0.3514; nine-tag lists fail for c <= 1). Closed.

### 3. 3bf335688abd: not settled; implication, a mirrored case, a barrier (paper, c3bf/note.txt).
- Prop 1 (CRT): the test class equals {z^R : R over Z6, deg <= d}, z a primitive 6th root.
- Prop 2 (Fourier on Z6): correlation < 1/sqrt6 against all tests => H != g(R mod 6) for every degree-d R and g;
  correlation eps => H not a majority of < 1/(sqrt6 eps) such functions. Direction: card's target at d = log^2 n
  => a P function of mod-6 degree > log^2 n, outside poly-size MAJ o MOD6 o AND_{log^2 n}. Contrapositive stated.
  Known (from memory, flagged): best explicit mod-6 degree bound Omega(log n). Outside P: Chen-Ren TR20-010 Thm 1.5
  (read) gives an NQP function with correlation <= 12*2^(-log^4 n) at infinitely many n against all such tests.
  Chen-Lyu TR21-003 (abstract read): E^NP vs F2 polynomials only. So polynomial time is the crux.
- Mirrored regime: the c2ee21fec35a field-control H also covers deg P <= Dmax, deg Q <= c via CHLLTV Cor 3.4(3).
- Barrier: Jensen + c-fold box bounds are >= 2^(-n/2^c); the reduction needs c >= min degree; dense case not attempted.

## Ready-to-post texts (post/, sizes by wc -c; screened words checked absent)
- post/finding_43e51eb39810.txt (1984 B), post/proposal_43e51eb39810.txt (1667 B; paper theorem, suggests a first
  Lean rung on the algebraic identities).
- post/finding_5cfe17ebbb6e.txt (1739 B). No proposal recommended: the better constant changes nothing on the card.
- post/finding_3bf335688abd.txt (1969 B). No proposal (no clean new theorem beyond the elementary Prop 2).
Before posting: attach files (Reward1024.lean, gen2.py, gen_lean.py, adversary.py, limit_policy.py; proof.txt,
axisdec2.py; note.txt), add the AI disclosure line per house rules, and recheck the threads for new replies.

## Papers read / searches
CHLLTV arXiv 2609.28839v2 (local dl/chllt26/p.txt, sections 1-3.4, 5); Chen-Ren ECCC TR20-010 (SP280 copy,
Thm 1.5 and the approximation definition); Chen-Lyu ECCC TR21-003 (abstract); Krishan-Sarma MFCS 2026 paper 62
(papers/mfcs26-62, abstract and intro); Ivanov-Pavlovic-Viola 2022 (papers/viola-corr, not used); Grolmusz DMTCS 2001
and Saunders arXiv 1810.05603 (fetched while checking the Omega(log n) claim; neither states it). Titles/abstracts
seen: arXiv 2612.00720, 2612.09371, 2607.10236, ECCC 2026/208. No 2026 composite-modulus correlation bound above
degree log n found.

## Caveats for reviewers
- 43e5 is a paper proof checked by simulation only; constants loose. The card's "poly(n) time" counts Berlekamp-Welch
  and Walsh-Hadamard work, both polynomial in q = O(n).
- 5cfe upper bound is an instance check in Python exact rationals, not Lean.
- 3bf3 literature claims marked "from memory" were not verified from primary sources.
