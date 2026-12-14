# 298: does the NEXP front localize? (locality barrier of Chen et al. against front_iff_ewtop)

Read 2026-12-14: Chen, Hirahara, Oliveira, Pich, Rajgopal, Santhanam, "Beyond Natural Proofs: Hardness
Magnification and Locality", ECCC TR19-168, November 20, 2019 (papers/tr19-168/t.txt, pdftotext; abstract,
sections 1.3 and 2.5, and the statements of section 5), and our nexp-front/front_iff_ewtop.lean (statements
of hard_prefix, prefix_circuit, nexp_hard_tables, forward, front_iff). The analysis is by hand.

## 1. The paper's definitions and locality theorem, as printed
- Abstract: "This is captured by a locality barrier: existing magnification theorems unconditionally show
  that the problems Q considered above admit highly efficient circuits extended with small fan-in oracle
  gates, while lower bound techniques against weak circuit models quite often easily extend to circuits
  containing such oracles."
- "Definition 11 (Local circuit classes). Let C be a circuit class (such as AC0[s], TC0_d[s], Circuit[s],
  etc). For functions q, ℓ, a : N → N, we say that a language L is in [q, ℓ, a]–C if there exists a sequence
  {E_n} of oracle circuits for which the following holds: (i) Each oracle circuit E_n is a circuit from C.
  (ii) There are at most q(n) oracle gates in E_n, each of fan-in at most ℓ(n), and any path from an input
  gate to an output gate encounters at most a(n) oracle gates. (iii) There exists a language O ⊆ {0,1}* such
  that the sequence {E_n^O} (E_n with its oracle gates set to O) computes L."
- "Theorem 2 (Locality Barrier for HM Frontier B). The following results hold.
  (B1^O) (Oracle Circuits from Magnification) For any ε > 0, MCSP[2^(n^1/3), 2^(n^2/3)] ∈
  Formula-O-XOR[N^1.01], where every oracle O has fan-in at most N^ε and appears in the layer right above
  the XOR leaves.
  (B3^O) (Extension of Lower Bound Techniques) For any δ > 0, InnerProduct over N input bits cannot be
  computed by N^(2−3δ)-size Formula-O-XOR circuits with at most N^(2−3δ) oracle gates of fan-in N^δ in the
  layer right above the XOR leaves, for any oracle O."
  (and B4^O, below the magnification threshold).
- The mechanism (section 1.3): "we can derive an unconditional circuit upper bound from this argument: If we
  stop right before we replace the calls to L' by an algorithm for L' ... it unconditionally follows that
  MCSP[...] can be computed by highly efficient Formula-XOR circuits containing oracle gates of small
  fan-in, for some oracle." And: "we only need the fact that there is some way of setting these oracles
  gates so that the resulting circuit or formula solves the original problem."
- It is not universal: "not every lower bound technique extends to circuits with small fan-in oracles"
  (their example: Parity and TC0 with n^(1−ε) oracle gates of fan-in n^ε).
So the barrier has two halves: (1) an UNCONDITIONAL local-oracle upper bound for the problem that the
magnification theorem needs to be hard, and (2) lower-bound techniques that survive such oracles.

## 2. The local form of our front
Write local(eps) circuits for fan-in-2 circuits of polynomial size that may also use gates computing an
arbitrary fixed function of at most n^eps of the circuit's wires (the paper's [poly, n^eps, poly]-Circuit;
"for an arbitrary oracle" = some oracle, as in (iii)). Facts:
- PPoly ⊆ local(eps)-PPoly ⊆ SIZE[2^(n^eps) poly(n)]. So "NEXP not in local-PPoly" is formally stronger than
  "NEXP not in PPoly" and follows from NEXP not in SIZE[2^(n^eps) poly].
- Counting survives: the number of local circuits of size s on m inputs is at most
  2^(O(s m^eps log s)) * 2^(m^eps * 2^(m^eps)) (wiring, and one oracle table per fan-in), far below
  2^(2^m). Most tables are hard for local circuits.
Direction A (a language gives a verifier; nexp_hard_tables, the census argument in the style of Williams):
  LOCALIZES. The proof turns a circuit for an accepted table into a circuit for L at one length and uses
  only two circuit operations: reading the table's first 2^n bits (prefix_circuit: "replaced by m − n
  constant-false gates") and using the table as the characteristic function. Both leave oracle gates
  untouched. The only change is the locality parameter: fan-in m^eps for the table on m inputs is
  n^(c eps) for the language at length n, with m = poly(n). So: if some L in NEXP is outside
  local(eps')-PPoly then a polynomial-time verifier with advice accepts some table and only tables without
  local(eps) circuits of size m^j. (Hand reading of the Lean proof; not re-proved.)
Direction B (a verifier gives the separation; `forward`): DOES NOT LOCALIZE, and it breaks at the easy
  witness lemma. `forward` starts from NEXP ⊆ PPoly and calls the easy-witness statement to get an accepted
  table with a small ordinary circuit (gates and/or/not of fan-in at most 2), contradicting the verifier.
  The local form would start from the weaker hypothesis NEXP ⊆ local-PPoly and need an accepted table with a
  small LOCAL circuit. The known proof of the easy witness lemma (Impagliazzo, Kabanets, Wigderson; from
  memory) uses the collapse of EXP to MA under small circuits: Merlin sends a circuit and Arthur evaluates
  it. A local circuit cannot be evaluated without the oracle tables, which have 2^(n^eps) bits; with them
  the protocol and the derandomization that follows work at subexponential size, where this win-win argument
  is not known to go through. So direction B in local form would be an easy witness lemma for circuits of
  size about 2^(n^eps), which I do not know to be proved.
  The mixed form is trivial and true: a verifier whose accepted tables are hard for local circuits is in
  particular a hard-table verifier, so front_iff_ewtop gives NEXP not in PPoly.

## 3. Is there a locality barrier for verifier analyses? No
The paper's barrier needs half (1): an unconditional local-oracle upper bound. For the front that would be:
"for every polynomial-time verifier with advice that accepts something, some accepted table has a small
local circuit". This is not known and is not a consequence of anything in our files; by direction A it
would give NEXP ⊆ local-PPoly-type collapses. What we have is only the conditional statement (under NEXP ⊆
PPoly, via the easy witness lemma), which is the hypothesis to be refuted, not a barrier.
Hence: an analysis showing that a proposed verifier accepts only tables that are hard even for local-oracle
circuits is NOT contradictory. It would prove the stronger statement NEXP not in local-PPoly. There is no
cheap sanity test of the form "the analysis must fail against local oracles".
What can be said for hub designs:
- "Survives small fan-in oracles" is a meaningful label: such an analysis, if correct, proves more than the
  card asks. It is a reason for extra suspicion, not a refutation.
- The front is an equivalence with no slack, unlike a magnification theorem; the locality barrier attaches to
  statements with an unconditional oracle upper bound, and the front has none.

## Not checked
The proofs in the paper; the local form of direction A was read off the Lean proof, not formalised; the
description of the easy witness proof is from memory.
