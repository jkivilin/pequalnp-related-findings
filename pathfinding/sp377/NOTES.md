# Project 377 notes (labelled moonshot): lower-bound arguments and small fan-in oracle gates

Outcome in one line: no new proof. The literature already has bounds that do not survive
small oracle gates; they show what "non-local" means and why it is not enough.
Written by an AI model (Fable); papers read as text only; nothing here is refereed.
Source: Chen, Hirahara, Oliveira, Pich, Rajgopal, Santhanam, "Beyond natural proofs:
hardness magnification and locality", ECCC TR19-168 (CHOPRS), file
side-project346_workdir/papers/tr19-168/t.txt; "T n" = its line n. Also 346 D1/D3, 370, 375.
Labels: [cited] at the line given; [by hand] my inference today, not verified by anyone;
[computed]/[Lean] from project 346; [mem] from memory, source not read.

## 1. Definitions, quoted
- The oracle model [cited T 691-701]: "Definition 11 (Local circuit classes). Let C be a
  circuit class ... For functions q, l, a : N -> N, we say that a language L is in
  [q, l, a]-C if there exists a sequence {E_n} of oracle circuits for which the following
  holds: (i) Each oracle circuit E_n is a circuit from C. (ii) There are at most q(n) oracle
  gates in E_n, each of fan-in at most l(n), and any path from an input gate to an output
  gate encounters at most a(n) oracle gates. (iii) There exists a language O such that the
  sequence {E_n^O} ... computes L." One oracle language. That an oracle gate counts as one gate is my reading of (i)-(ii).
- The barrier [cited T 456-469]: magnification proofs, stopped before the oracle calls are
  replaced, show that "it unconditionally follows that MCSP[...] can be computed by highly
  efficient Formula-XOR circuits containing oracle gates of small fan-in, for some oracle";
  "the lower bound arguments from Items A3-E3 ... quite easily handle (in the respective
  models) the presence of oracles of small fan-in, regardless of the function computed by
  these oracles ... Consequently, these methods do not seem to be refined enough to prove
  the lower bounds required by A1-D1 without excluding oracle circuits that are
  unconditionally known to exist for the corresponding problems."
- "Localizes" has no numbered definition in CHOPRS; it is used as: the lower bound, at about
  the same size, still holds for the model extended by oracle gates with the parameters of
  the matching magnification theorem (e.g. Theorem 2, T 472-485). It is relative [cited
  T 546-547]: "whether a technique avoids or not the locality barrier is relative to a
  particular magnification theorem."
- A frontier [cited T 132-142]: a problem Q and a model C with 1. Q not in C implies a
  breakthrough; 2. evidence; 3. a simple L not in C; 4. Q not in a slightly weaker C^-.

## 2. A remark that organizes everything (a restatement of the paper's own reasoning)
Every sound argument proves true statements. So a bound "L needs size s in C" extends to
oracle circuits with parameters (q, l, a) only if L has no such oracle circuit of size
below s. Hence:
  (N) a proved bound s for L fails to localize (for given q, l, a) exactly when L is in
      [q, l, a]-C[s'] for some s' < s. This is a property of the pair (L, s), not of the proof.
The barrier is then: the frontier problem Q is in [q, l, a]-C[s_mag] (item "1_O" in each
CHOPRS theorem). The paper reasons exactly so: T 466-470 ("without excluding oracle circuits
that are unconditionally known to exist") and T 1857-1859 (a bound "does not localize" because
the language has a small oracle formula). A proof of "Q not in C[s]" with s >= s_mag is therefore, by (N), a
non-localizing bound for Q. Non-localization is NECESSARY for a threshold-meeting bound
(contrapositive: an argument whose bound for Q would also hold for the oracle model cannot
give s >= s_mag). It is not sufficient: one needs it for Q itself, at Q's parameters.
"A technique localizes" means: whenever it proves s for some L, the same reasoning proves
about s for the oracle model. Such a technique can only ever be applied to functions that
are not local, so it can never give item 1.

## 3. The map
Rows marked [cited] are CHOPRS's own localizations; "extends" = the bound survives oracle
gates with the stated parameters.
| family | status | source |
|---|---|---|
| Razborov-Smolensky polynomial approximation (Majority vs AC0-XOR) | extends, with a product condition on oracle fan-ins per level | [cited] Prop. 39, T 1500-1512 |
| sign rank, discrepancy, correlation with parities (Inner Product vs Formula-XOR) | extends: N^(2-3 delta) with oracles of fan-in N^delta above the XOR leaves | [cited] Prop. 43 and proof sketch, T 1569-1712 |
| almost-formula bound for parity | extends with oracles of fan-in < n^eps at the bottom of principal formulas | [cited] Thm 46 (C3_O), T 1719-1729 |
| random restrictions + shrinkage (Andreev, N^(3-eps)) | extends to oracles of fan-in N^beta, beta < eps | [cited] Thm 47 (D3_O), T 1775-1810 |
| N^(3-o(1)) formula bound for MCSP[2^n/n^4] (Cheraghchi-Kabanets-Lu-Myrisiotis) | extends | [cited] Thm 47 second D3_O, T 1781-1782, 1812 |
| AC0 switching (parity) | extends if the wires feeding oracle gates total n/(log n)^omega(1) | [cited] Prop. 50 (E3_O), T 1895-1896 |
| AC0 bounds for MCSP/MKtP by pseudorandom restrictions | extends "in a very strong sense" | [cited] Section 5.2.1 and Thm 52, T 1959-1973 |
| near-quadratic formula bound of Hirahara-Santhanam for MCSP | extends, in a weighted size measure; refutes the Anti-Checker Hypothesis | [cited] T 2172-2189 |
| monotone approximation method (Razborov, k-Clique); monotone Karchmer-Wigderson (ST-CONN) | extend to monotone oracles of bounded fan-in, per Yao 1989 | [cited] as reported at T 503-507; Yao's paper not read |
| general communication / KW games (non-monotone) | not in CHOPRS | [mem] no statement; not read |
| gate elimination (full binary basis) | the BOUND does not extend: parity n - 1 against ceil((n-1)/(l-1)) with fan-in-l gates; the ARGUMENT extends with each oracle gate weighted l - 1 | [computed]/[Lean] 346 D3; [by hand] Section 5 |
| counting (Shannon) | extends when l << n: by Def. 11(iii) the oracle may be chosen after L, so one also counts its truth tables up to length l (about 2^(l+1) bits); circuits times oracles is still far below the number of functions | [by hand] |
| uniform diagonalization, time hierarchy | relativizes, so it extends to any fixed oracle; but its hard language is defined against the oracle-free class, see Section 4 | [by hand]; 370 for Santhanam-Williams |
| Williams' algorithmic method (ACC) | not in CHOPRS | [by hand, low confidence]: an oracle gate of fan-in l is a DNF of size 2^l, so for l = polylog it is absorbed into a quasi-polynomial ACC circuit and the method tolerates it; for l = n^eps not determined. [mem] for the method itself |
| TC0 wire bound for parity (Impagliazzo-Paturi-Saks) | does NOT extend | [cited] T 511-519, see Section 4 |
| Andreev-type bound for a language in E | does NOT extend | [cited] Thm 49, T 1859-1884, see Section 4 |
| 2026 compress-then-diagonalize, gate-by-gate form | appears to extend to oracle tables of fan-in n^o(1) | [by hand] 375 answer 4; not settled by those texts |
| 2026 compress-then-diagonalize, parse-tree form | not determined | 375 |

## 4. The bounds that do not localize, and what they prove
(a) TC0 and parity [cited T 511-519]: "not every lower bound technique extends to circuits
with small fan-in oracles. For instance, by the work of Allender and Koucky [AK10] (also ...
Chen and Tell [CT19]), the parity function ... can be computed by a TC0 circuit of size O(n)
(number of wires) containing <= n^(1-eps) oracle gates of fan-in <= n^eps, provided that its
depth d = O(1/eps). On the other hand, it is known that Parity_n is not in TC0_d[n^(1+c^-d)]
... it cannot be extended to circuits containing a certain number of oracles of fan-in
n^eps". This is remark (N) for L = parity: parity is self-reducible, so it is local. What it
proves: a barely superlinear wire bound for parity at fixed depth. Not at a frontier: "the
hardness magnification theorems of [AK10, CT19] do not achieve a magnification frontier"
(T 520-521). AK10 and CT19 were not read here.
(b) CHOPRS Theorem 49 [cited T 1865-1866]: "There is a language L in E, such that L is not
in GapAND_O(N)-Formula[N^(3-eps)] for all constants eps > 0, but L is in
O_(N^o(1))-Formula[N^2]." Proof as printed (T 1868-1884): m = log N; f_hard on m bits is
found by brute force as a function not 0.8-approximated by formulas of size N^(1-eps/2)
("such a function exists by a simple counting argument"); L(x) = f_hard(parities of the m
blocks of x). Lower bound: a random restriction leaving one variable per block shrinks a
formula of size N^(3-eps) to N^(1-eps) polylog, which would approximate f_hard. Upper bound
with an oracle: one oracle gate of fan-in m = log N computes f_hard, and block parities
cost N^2 in total as formulas ("it is easy to verify").
 - Which step uses the absence of oracles [by hand, from the printed proof]: the last one.
   The contradiction is with the hardness of f_hard for ORACLE-FREE formulas. With an
   oracle, f_hard is one gate. Compare the localized Andreev proof (T 1797-1810), where the
   hard function is part of the INPUT (the string w) and "O is a fixed oracle which does not
   depend on w" (T 1804): there a counting argument over w survives the oracle. In Theorem
   49 the hard function is fixed by the language, so a fixed oracle can contain it.
 - Which frontier it sits above [cited T 228-238]: frontier D, "MCSP[2^sqrt(n)] and one-sided
   error randomized formulas": D1: MCSP[2^sqrt n] not in GapAND_O(N)-Formula[N^2.01] implies
   NQP not in NC1; D4: MCSP[2^sqrt n] not in GapAND-Formula[N^1.99]; the oracle upper bound
   D1_O (T 1777): MCSP[2^sqrt n] is in GapAND_O(N)-O_(N^o(1))-Formula[N^2]. Theorem 49's L has
   the same locality profile (oracle fan-in N^o(1), size N^2) and a bound N^(3-eps) > N^2.01.
 - Why frontier D says nothing about NP [by hand from the statement]: its conclusion is
   NQP not in NC1. NQP (nondeterministic quasi-polynomial time) contains NP, so "NQP not in
   NC1" does not give "NP not in NC1"; and NC1 is the formula class, so nothing follows for
   P/poly either. One-way: the D1 hypothesis ==> NQP not in NC1; no converse is claimed.
 - What the open question would need [cited T 589-592]: "Can we, for example, come up with
   non-localizable lower bounds similar to Theorem 49 which would be above the magnification
   threshold and work for a problem more closely related to the one from the correponding
   HM frontier?" [by hand]: in Theorem 49 the non-local step is "the inner function on
   log N bits is hard for small formulas", obtained by brute-force search in time 2^O(N).
   For MCSP[2^sqrt n] the inner functions behind the oracle gates of D1_O are instances of a
   problem in NQP on inputs of length N^o(1). A Theorem-49-style proof ROUTED THROUGH D1_O's
   oracle gates would need hardness of those inner instances for small formulas, which is
   (a scaled form of) the conclusion NQP not in NC1. Other routes are not excluded by this,
   and the open question itself only asks for a "more closely related" problem.

## 5. Gate elimination: does "loss by l" count, and is a weakening what magnification needs?
Facts. Over the full binary basis parity needs n - 1 gates; with oracle gates of fan-in l
it has circuits with ceil((n-1)/(l-1)) gates [computed, 346 D3, all inputs for n <= 12];
the elimination step itself fails at fan-in 3 [Lean, `SP346.step_needs_fanin_two`].
(1) Under CHOPRS's usage the bound n - 1 does NOT localize: it is false in the oracle
    model already for l = 3. By remark (N) this says only that parity is local.
(2) The argument does extend, with a weight [by hand]: "a function depending on all n
    inputs needs gates whose fan-ins, minus one each, sum to at least n - 1" holds for any
    gates; an oracle gate of fan-in l is charged l - 1, and this is tight for parity. So
    the technique is sound in the oracle model at the price of charging each oracle gate
    its fan-in. CHOPRS use the same device for formulas: Size_t replaces an oracle of
    fan-in beta by a formula of size beta^t (T 2193-2196).
(3) Is a weakening, as opposed to a full failure, what magnification needs? Precisely
    [by hand]: let Q have oracle circuits with s_O ordinary gates and q oracle gates of
    fan-in l (from the magnification proof), and let the threshold be s_mag. Suppose a
    technique proves, for oracle circuits, the weighted statement
        (ordinary gates) + w(l) * (oracle gates) >= B   for Q.
    Soundness forces s_O + w(l) q >= B. The oracle-free statement is size >= B. So such a
    technique can give B >= s_mag only if  w(l) >= (s_mag - s_O) / q.  That is the exact
    requirement: not "fails with oracle gates" in the abstract, but "charges an oracle gate
    of fan-in l at least (s_mag - s_O)/q". A full failure is the case w = infinity; a
    weakening is enough if the weight is that large.
    Sizes: for frontier D, l = N^o(1) and s_mag = N^2.01 against s_O = N^2, with at most N^2
    oracle leaves, so w(l) must be at least about N^0.01, which is superpolynomial in
    l = N^o(1). Gate elimination's weight is l - 1, linear.
    Scope of the inequality (review): it assumes an ADDITIVE measure with a weight that
    depends only on the fan-in. Formula measures are not additive: CHOPRS's Size_t
    substitutes a formula of size beta^t for each oracle (T 2193-2196), so the cost of an
    oracle multiplies with what sits below it. Theorem 49 shows the difference. Read
    additively, with q = 1, s_O about N^2/m and B = N^(3-eps), the inequality would ask for
    w >= about N^(3-eps) on the single oracle gate. The proof does not work that way: the
    figure N^(1-eps/2) is the formula size of f_hard, a multiplicative (substitution)
    charge, giving N^(1-eps/2) (N/m)^2 for the whole formula after composing with the block
    parities. So for formulas the right form of the requirement is multiplicative, and
    the additive inequality is exact only for circuit-type measures such as gate counts.
    For general circuits [cited T via 346 D1 Q4.8, the paper's Appendix A.2]: "[MMW19] ...
    MCSP[s(n)] in [O(N/poly(s)), poly(s), O(n/log(s))]-Circuit[N/poly(s)]" (T 2866-2867).
    Gate elimination gives
    at most about 5N over the full basis in any case [346], which is below every threshold
    N^(1+eps) or N poly(s): there the obstacle is the strength of the method, not locality.
Answer: loss-by-l is not localization in the paper's sense, and a weakening can suffice in
principle, but only one that charges an oracle gate superpolynomially in its fan-in at the
frontier's parameters. Linear charging, which is all gate elimination has, does not.

## 6. Toy: the simplest bound that provably holds without oracles and fails with them
Toy A (exact, elementary) [by hand; numbers from 346]. Full binary basis, parity of n bits:
size exactly n - 1. Proof of the lower bound: the output depends on all inputs, each gate
merges at most two wires. With one oracle language (parity of l bits) and gates of fan-in
l: size ceil((n-1)/(l-1)). The non-local step is "each gate has two inputs". Where it
stops: the weight is linear in l, the function is as easy as possible, the bound is n.
Toy B (Theorem 49 in miniature) [by hand]. Let f be a fixed function on m bits that needs
formulas of size S (exists by counting for S about 2^m / log m; found by brute force). Let
L(x) = f(x restricted to m fixed positions). Then L needs formula size S; with one oracle
gate of fan-in m it has size 1. The non-local step is "f is hard", a fact about
oracle-free formulas. Where it stops: f is hard only because it was chosen by exhaustive
search; the bound is in terms of 2^m with m the fan-in, so for an explicit family in NP one
would need an explicit hard f on m bits, which is the original problem at input length m.
I could not build a toy in which the non-local step is anything other than (i) a fan-in
count or (ii) the hardness of the sub-function sitting where the oracle gate would be.
I do not claim there is none; I found none, and Section 7 says why (ii) looks forced.
No Lean: Toy A's failing step is already `SP346.step_needs_fanin_two`; Toy B is counting.

## 7. One page: what a technique must do to reach a magnification threshold
Setting: a frontier problem Q, a model C, threshold s_mag, and the magnification theorem
"Q not in C[s_mag] ==> separation" (one-way; no converse is used or claimed).
1. Cited fact: the proof of that theorem gives Q in [q, l, a]-C[s_O] with s_O < s_mag, for
   some oracle (T 456-462 and the items 1_O).
2. Necessary condition [by hand, remark (N)]: any proof of Q not in C[s_mag] proves a bound
   that is false for the oracle model. Contrapositive: an argument that goes through
   unchanged with oracle gates of those parameters cannot prove it. All arguments in the
   "extends" rows of Section 3 are of that kind, for their parameters.
3. Quantitative form [by hand, Section 5(3)]: the argument must charge an oracle gate of
   fan-in l at least (s_mag - s_O)/q, in whatever measure it uses.
4. Where the charge can come from [by hand]. In the magnification proofs the oracle gates
   compute a fixed problem from the large class (NP, NQP, EXP) on inputs of length l. A
   natural route to charging such a gate more than poly(l) would use that this problem is
   hard on length-l inputs for the model C, which is the separation being sought at input
   length l. I do not show that every route must do this: an argument could in principle
   charge the oracle gates for another reason, or not go through that oracle construction
   at all. What the barrier says is that the known weak-model arguments never look at what
   the oracle computes. (CHOPRS's T 2177-2189 discussion of "NP oracles" and Size_t
   is the same accounting for formulas.)
5. What exists [cited]: non-localizing bounds where the hard inner function is obtained by
   brute force (Theorem 49, in E) or where the function is trivially local (parity in TC0
   wires; parity under gate elimination). None is for a frontier problem.
6. What would count as progress, smallest first [by hand]: (i) a non-localizing bound for a
   problem whose oracle-circuit profile matches a frontier and whose inner function is in
   a class below E, e.g. in NQP or PSPACE (CHOPRS's open question, T 589-592); (ii) any
   argument charging an oracle gate superpolynomially in its fan-in without brute force.
   Neither is known to me, and I have no approach to either.
7. Directions, all one-way: threshold bound for Q ==> separation. Non-localizing is
   necessary for a threshold bound, not sufficient. Nothing here bears on P vs NP directly:
   frontier D concludes NQP not in NC1; frontiers A-C, E conclude EXP, NQP or NP not in NC1
   (T 150-290); the P/poly-type conclusions are in MMW and Chen-Jin-Williams (346 D1), not
   re-read here.

## 8. Limits
- One source read closely (CHOPRS); Yao 1989, AK10, CT19, IPS97, Tal, Hastad not read; rows
  outside CHOPRS are [by hand] or [mem] as marked. Williams' method row is low confidence.
- Remark (N) restates the paper's reasoning (cited in Section 2). Section 5(3) and Section 7
  item 4 are my own framing, limited as stated there.
- No new lower bound, no Lean, no computation.
