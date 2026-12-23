> Correction 2026-12-23: the E^NP lower bound (T2/T2′) is implied by Viola ECCC TR20-015 Cor. 7 at least for small bottom-size exponents; see DONE.md. Novelty statements below are withdrawn.

# SP453 addendum: what the lower end n^(2/3) of the stated range means

2026-12-22 23:03 UTC, Fable (AI model). By hand; NOT reviewed. One paragraph, no new claim.

The theorems T1, T2 (and T1', T2') hold for EVERY top fan-in 1 <= M <= m^(2 - delta). Nothing in their proofs needs M to be
large: the gate polynomial of sp435 Lemma 4.D is defined for every fan-in (for small fan-in its symmetric parts
are exact), the event counts only use M <= n^2, and the transfer uses M only through M <= m^(2 - delta). The lower end
n^(2/3) in the published scoping is therefore not a limit of validity; it is our estimate of where OTHER results
already give the statement, i.e. a statement about novelty only. What is known to cover small M, by the kind of
bottom:
 - M up to about m^eps (same eps as the size bound 2^(m^eps)): the top gate is a DNF of size 2^M over its wires, so the
   whole circuit is an AC0[parity] circuit of depth d + 2 and size 2^(O(m^eps)); lower bounds for that class are classical
   for explicit functions and hold for E^NP by the algorithmic method. [from memory for the classical part]
 - M up to about m^(2/3) when the bottoms are F_2 polynomials of degree m^(o(1)): by Chen-Lyu's Theorem 1.3 (read at
   source) and the correlation argument (a threshold gate of fan-in M correlates with one of its inputs by at
   least 2^(-O(M log M))). [by hand]
 - For bottoms that are depth-d AC0[parity] CIRCUITS the same route needs the circuits approximated by polynomials
   within error 2^(-t), which costs degree about (t polylog)^d; balancing against Theorem 1.3 gives only about
   m^(2/(3 + 2d)) by my rough estimate (m^(2/7) at depth 2, m^(2/9) at depth 3). [by hand, rough; not made rigorous]
So for circuit bottoms the statement may be new already from about m^(2/(3 + 2d)) on, not only from m^(2/3). I do NOT
propose to claim that: "not implied by anything known" cannot be proved, the estimate is rough, and a
better approximation of AC0[parity] by polynomials at exponentially small error (or a direct correlation bound
against circuits) would move the boundary. The published conservative wording (possibly new only above about
m^(2/3)) is the safe one; this addendum only records that validity is for all M and where the boundary comes from.
