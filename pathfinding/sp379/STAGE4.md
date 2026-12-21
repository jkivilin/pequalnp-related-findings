# SP379 stage 4: Chen-Jin-Williams, "Sharp threshold results for computational complexity"

2026-12-20 11:52:28 UTC. Written by an AI model (Fable); not reviewed. Paper read as text (the user supplied the
published version; papers/tr20-065/dl). R n = line n of dl/t_raw.txt (reading order); C n =
line n of dl/t.txt (two columns). Read: Section 1.1 with Theorems 1.3-1.6, the comparison
with prior work, the locality remark, Theorems 1.16-1.18, Theorem 5.1 and the proofs of
Theorems 1.3 and 1.4 (R 1380-1467). NOT read: the lower-bound proofs (Sections 3, 5.2),
the quantified-derandomization and obstruction parts beyond their theorem statements.
An earlier version of this file was written from the abstract only; it is replaced.

## 1. Statements [cited]
Model (Definition 1.1, R 190-192): "A probabilistic formula is a distribution F over De
Morgan formulas. We say F computes a function f, if for all x, Pr[F(x) = f(x)] >= 2/3."
(two-sided error; CHOPRS's GapAND and Atserias-Mueller's PFML are one-sided.) Remark 1.2
(R 198-203): it "can always be written as an 'Approximate-Majority' of O(n) De Morgan
formulas". n is the length of the truth table.
Theorem 1.3 (R 232; item (1) at R 250-252, (2) at R 143-145, (3) at R 146-147 and 162-165), "adapting
[19]" (their sparse-NP paper):
 (1) "If there is an eps > 0 such that for all sufficiently small alpha > 0, MCSP[n^alpha]
     does not have n^(2+eps)-size probabilistic formulas, then parity-P is not in NC1."
 (2) the same for MKtP[n^alpha], "then EXP is not in NC1".
 (3) "If there is an eps > 0 and a family of languages {L_beta} (indexed over beta in
     (0,1)) such that L_beta is a 2^(n^beta)-sparse NP language and for all beta L_beta
     does not have n^(2+eps)-size probabilistic formulas, then NP does not have n^k-size
     formulas, for all k."
Theorem 1.4 (R 169-174): "For any unbounded function f(n), the following hold. (1) If
there is a d > 0 such that MCSP[(log n)^d] does not have n^2 (log n)^f(n)-size
probabilistic formulas, then parity-P is not in NC1. (2) ... MKtP[(log n)^d] ... then EXP
is not in NC1."
Theorem 1.5 (R 194-207): "There are c > 0, d > 0, K > 0 such that for all t(n) satisfying
c log n < t(n) <= n/20, and s(n) satisfying (log n)^d < s(n) <= n/(200 log n), (1)
MKtP[t(n)] does not have probabilistic formulas of n^(2 - K/log log n)/t(n) size. (2)
MCSP[s(n)] does not have probabilistic formulas of n^(2 - K/log log n)/s(n) size."
Theorem 1.6 (R 228-230): "For every alpha in (0,1) and eps > 0, MCSP[n^alpha] doesn't have
probabilistic n^(2+alpha-eps)-size formulas."
Their summary (R 269-272): the theorems "show an arbitrarily small gap between the
magnification threshold and known lower bounds for probabilistic formulas".

## 2. The coordinator's questions
- The parity-P snippet: CONFIRMED, as Theorem 1.3(1) and, in polylog form, Theorem 1.4(1).
  The abstract's "#SAT does not have log-depth circuits" is a consequence of it (parity-P
  not in NC1 implies it; not conversely).
- Exact proven bound: n^(2 - K/log log n)/s(n) for every s between (log n)^d and
  n/(200 log n), constants d, K not given numerically in the statement; so the "o(1)" of
  the abstract is K/log log n. For s = n^alpha also n^(2+alpha-eps) (Theorem 1.6).
- Exact threshold: n^2 (log n)^f(n) for ANY unbounded f, at s = (log n)^d (Theorem 1.4).
- Exact upper bound behind it [cited, from the proofs]: Theorem 5.1 (R 1434-1445): a
  kernel H on Theta(log S_sparse) bits, "computable in nondeterministic O(n) time with one
  oracle query to f", and "a randomized O(n)-time algorithm ... using O(log n) random
  bits, O(log S_sparse) bits of advice, and only O(1) non-adaptive oracle queries to H ...
  each bit of the queries ... is a parity of a subset of the input x". S_sparse is the
  SPARSITY (number of YES instances), so for MCSP[(log n)^d] the fan-in log S is
  O~((log n)^d) (R 1465-1466), not O(log s). Each query bit costs O(n^2) as a De Morgan
  formula (R 1382-1383) and there are O(1) O~((log n)^d) of them. So, unconditionally: a
  probabilistic oracle formula of size n^2 O~((log n)^d) with O(1) oracle gates of fan-in
  O~((log n)^d), plus O(log S) advice bits; and n^2 (log n)^O(d) without oracle gates under
  parity-P in NC1 (R 1463-1467). (Corrected after review: my first version said O(n^2)
  and fan-in "about (log n)^d" from the size parameter.)
- An NP-level conclusion for MCSP itself: YES (corrected after review; my first version
  misread this). "L is f(n)-sparse if |L_n| <= f(n)" (R 647-648) is an upper bound, and
  MCSP[(log n)^c] is in NP with 2^(O~((log n)^c)) YES instances, hence 2^(n^beta)-sparse
  for every beta (Thm 5.1 is applied with the upper bound S_sparse := 2^(n^beta), as in the
  paper's proof, query length O(n^beta), R 1375-1376). So Theorem 1.3(3) applies with L_beta = MCSP[(log n)^c] (or
  MCSP[n^(beta/2)]): an n^(2+eps) probabilistic-formula lower bound for MCSP gives "NP does
  not have n^k-size formulas, for all k", as well as parity-P not in NC1. The paper says so
  (R 236-237): "MCSP[n^o(1)] (or any sparse-enough NP problem, by Item (3) of Theorem
  1.3)". Theorem 1.5(2) is then a proven bound for a valid sparse family. The proof of
  (3) (R 1385-1391) sets "beta <= eps/2k".
- Why the two thresholds give different classes [cited + by hand, per review]: H is
  computable in nondeterministic O(n) time on Theta(log S) input bits (R 1437-1438). That
  is NP in H's input length only when log S = n^Omega(1), so the NP route needs n^eps of
  room: threshold n^(2+eps), conclusion about NP (fixed-polynomial formulas, not NP not in
  NC1). At the polylog threshold (Theorem 1.4) only (log n)^f(n) of room is left, S is
  2^polylog, O(n) time is exponential in H's input length, and the paper uses instead "H in
  (Sigma_2 P)^(parity P) if f = MCSP[S_sparse]" (R 1444-1445), which collapses to NC1 under
  parity-P in NC1 (R 1393-1401): conclusion parity-P only. So:
      n^(2+eps)            ==>  NP has no n^k-size formulas for all k, and parity-P not in NC1;
      n^2 (log n)^omega(1)  ==>  parity-P not in NC1 only.        (both one-way)
  My first version gave "parities of the truth table of a guessed circuit" as the reason;
  that describes Atserias-Mueller's kernel (STAGE3 Section 4), not the reason for the
  split here. The paper has no remark on reaching NP not in NC1.
- Locality [cited, R 328-349]: "In [18], a barrier ... ('The Locality Barrier') was
  formulated ... It is discussed in [18] (HM Frontier D) that our magnification result
  for probabilistic formulas is also subject to this barrier."

## 3. What this does to our stage-3 table and to my first proposal
- The MCSP/probabilistic-formula frontier is sharper than the D row suggested: proven
  n^(2 - K/log log n)/s against needed n^2 (log n)^omega(1) at s = polylog. The remaining
  factor is n^(K/log log n) times polylog.
- My first PROPOSAL-stage5 ("the real threshold should be n^2 polylog") is Theorem 1.4 of
  this paper. It was not a new idea; the proposal is rewritten.
- Rows and candidate nodes/edges in data/thresholds.yaml are now cited (16 rows, 7
  candidate nodes, 6 candidate edges); the abstract-only entries are gone.

Reviewed by another AI model (Opus); fixes applied 2026-12-20 11:57:58 UTC (one major misreading of mine about
Theorem 1.3(3), corrected in Section 2).

## Limits
Lower-bound proofs not read (so where K/log log n comes from is not established here);
QD and obstruction rows rest on theorem headers and the abstract; the oracle form of the
upper bound is my reading of Theorem 5.1.
