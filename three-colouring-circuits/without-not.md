# Without NOT, formulas for the same function need 2^(cn) leaves

On paper only, not in Lean; the reduction was also tested by program on small cases.

**Claim.** There are constants c > 0 and D, and arbitrarily large graphs G with n vertices and degrees at most D, such that every formula of AND and OR gates for list three-colouring of G has at least 2^(cn) leaves.

## The theorem it rests on

T. Pitassi and R. Robere, *Strongly exponential lower bounds for monotone computation* (STOC 2017, ECCC TR16-188). Take a system of constraints, each on d variables over a finite alphabet Σ. The input gives each constraint its truth table, N bits in all, and the question is whether some assignment satisfies every constraint. For suitable systems in which d, |Σ| and the number of constraints on each variable are bounded, every formula of AND and OR gates for this function has size 2^(Ω(N)).

## The reduction

For each such system we build a graph of bounded degree with O(N) vertices. Every list bit is fixed or is one of the N input bits, unchanged, so an AND/OR formula for list colouring gives one for the constraint function that is no larger.

The colours are 0, 1, 2. A *Boolean* vertex has the list {0, 1}. Three gadgets join Boolean vertices (new vertices z, m with the lists shown):

- **IMP(u, w)** forbids exactly u = 1, w = 0: the path u – z{1,2} – z'{0,2} – w.
- **NAND(u, w)** forbids exactly u = w = 1: the path u – z{1,2} – z'{1,2} – w.
- **OR(s, a, b)** forbids s = 1, a = b = 0, and also s = 0, a = 0, b = 1, which does no harm below: a – z{0,2}; b – y{0,1} – z'{0,1}; and m{0,1,2} joined to z, z' and s.

The graph:

- a Boolean vertex y(i, σ) for each variable i and symbol σ ("x_i = σ"), with NAND(y(i, σ), y(i, τ)) for σ ≠ τ;
- a Boolean vertex s(C, α) for each constraint C and tuple α ("C uses α"), with IMP(s(C, α), y(i, α_i)) for each variable i of C. Colour 1 is on its list only if the truth table of C allows α. This is the only place where the input enters;
- for each constraint a binary tree over its tuples: a Boolean vertex for each inner node, OR(node, left child, right child), and the root forced to 1 by a neighbour with the list {0}.

*An assignment gives a colouring.* Put y(i, σ) = 1 iff x_i = σ, and s(C, α) = 1 iff α is x on C. In each tree give 1 to the nodes above that one tuple and 0 to the rest. At an OR gadget s is then the OR of a and b, so neither forbidden case occurs.

*A colouring gives an assignment.* The roots are 1, so by OR some tuple of each constraint has s(C, α) = 1. It is allowed by the truth table. By IMP its vertices y(i, α_i) are 1, and by NAND each variable has at most one such symbol, so the chosen tuples agree.

## What stays open

Whether *circuits* without NOT gates need 2^(cn) gates here. As far as we know, no bound of that size is known for any explicit function.
