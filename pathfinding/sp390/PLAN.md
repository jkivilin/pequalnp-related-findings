# SP390 plan: a Lean core of a hardness-magnification theorem

2026-12-21 14:21:20 UTC, Fable (AI model); not reviewed.

## Choice
Candidate (b'): the kernelization step behind the magnification theorem for k-Vertex-Cover
(Oliveira-Santhanam Theorem 7) and its locality statement (frontier E of the locality
paper). Not (a), (b) or (c) of the brief; reasons:
- It is the most self-contained: a purely combinatorial lemma about finite graphs, with no
  circuit model, no oracle machinery and no probability.
- It is exactly where locality comes from in this frontier [cited]. OS = Oliveira-Santhanam
  (../side-project384_workdir/papers/user-supplied/os18-magnification.txt), T = the locality
  paper (../side-project346_workdir/papers/tr19-168/t.txt):
  OS 556-559: "Let T be a kernelization routine for k-Vertex-Cover which maps inputs
  represented by m bits and with a parameter k to an instance of Vertex-Cover whose size is
  poly(k)"; OS 566-571: the argument is complete once T is implemented by almost-linear
  size AC0 circuits, which "requires low-level implementations".
  T 1889-1891 (Proposition 50, E1_O): "(n - k)-Clique is in (AC0_d)^O[m^(1+eps_d)] ... and the
  corresponding circuit employs a single oracle gate O of fan-in at most O((log n)^(4C))";
  T 1896-1898: "the circuit in [OS18] simulates a well-known kernelization algorithm for
  k-Vertex-Cover".
- (a) MMW Theorem 1.1 needs oracle circuits and Sigma_3 SAT gates to be even stated; (b) OS
  Theorem 2 is probabilistic; (c) alone is a two-line logical remark (included below as a
  lemma, for the record).
The papers do not spell the kernelization out (OS defers to its full version, not in hand).
I formalize the standard high-degree kernelization (usually attributed to Buss), which has
the parameters the papers state: a kernel of at most k^2 edges, hence at most 2 k^2
non-isolated vertices, hence an adjacency matrix of at most 4 k^4 bits, matching the fan-in
O((log n)^(4C)) for k = (log n)^C. [cited, added after review] T 1900-1903 states the routine's output: "a graph H containing
O(k^2) vertices and a new parameter k_H <= k ... described by a string of length O(k^4)",
fed to the single oracle gate; those are this kernel's parameters. Only "exactly this
routine, step for step" remains my reading [by hand]; the full version of OS is not in hand.

## The informal statement to formalize
Let G be a finite simple graph and k a number. H = the set of vertices of degree > k.
G' = G with every edge touching H removed.
1. (forced vertices) Every vertex cover of size at most k contains H.
2. (reduction) G has a vertex cover of size at most k iff |H| <= k and G' has a vertex
   cover of size at most k - |H|.
3. (small kernel) G' has maximum degree at most k; a graph of maximum degree d with a
   vertex cover of size c has at most d c edges; so in the positive case G' has at most
   k (k - |H|) <= k^2 edges, and at most 2 k^2 vertices of positive degree.
4. (kernel form) G has a vertex cover of size at most k iff |H| <= k, G' has at most
   k (k - |H|) edges, and G' has a vertex cover of size at most k - |H|.
5. (the locality remark, abstractly) if a lower-bound technique, whenever it applies,
   excludes every circuit of a class with oracle gates for every oracle, and the problem
   has such a circuit for some oracle, then the technique does not apply to the problem.
How it reads as locality [by hand, one-way]: by 4, the n^2-bit instance is decided by (i)
degree tests "more than k neighbours", (ii) counting up to k and up to k^2, and (iii) ONE
question about an object of size poly(k), independent of n. (i)-(ii) are what the papers
implement in AC0 for k = polylog n; (iii) is the single small-fan-in oracle gate.

## What stays informal
The AC0 implementation of (i)-(ii) and of extracting the kernel onto O(k^4) wires; all
circuit sizes (m^(1+eps)); the step "NP in NC1 implies the kernel question has small
constant-depth circuits"; the translation to (n - k)-Clique; Proposition 50's second half
(E3_O, parity against circuits with oracle gates). So: a checked core lemma, not the
theorem; nothing toward NP by itself.

## Lean
One file, lean/BussKernel.lean, import Mathlib, namespace SP390; SimpleGraph on a Fintype;
no sorry, no new axioms; compiled from pequalnp-proofs/lean under fate; #print axioms for
every theorem. Expected: about 200 lines; no new mathematics.
