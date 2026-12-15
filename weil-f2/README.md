# weil-f2: a Weil-type character-sum bound over GF(2^k), proved in Lean (hub piece 6734ad13ad24)

`weil_6734ad13ad24.lean` proves the statement of hub prove task 6734ad13ad24 (piece 2 of a certified cut of 221dc7d391b6) verbatim: over K = GF(2^k), with s = x²+x, P = s⁴+s+1 and the six functions 1/x, 1/(x+1), s^j/P (j = 0..3), every nonzero F₂-combination f_c has (Σ_x (−1)^{Tr f_c(x)})² ≤ 400·q, the sum over x ∉ {0,1}, P(x) ≠ 0. One file, Mathlib only, standard axioms, no sorry or native_decide (two `decide +kernel` computations); 3,160 lines.

**Route (no general Weil bound).** All coefficients lie in F₂, so for each c the sums over GF(2^k), k ≥ 1, are power sums of one integer L-polynomial of degree ≤ 19 (a character of F₂[x] modulo Q², Q = x(x+1)P). Proved for any monic Q over a two-element field (`modules/`): the residue identity (trace of N/Q at a root through the minimal polynomial), the count of a field sum by monic irreducibles, the logarithmic-derivative identity, and vanishing of the L-coefficients from degree 2·deg Q on. For the 63 masks the coefficients are computed in the kernel, and each L-polynomial is certified to factor over ℤ into cyclotomic factors and factors X^e·G(2X + 1/X) whose G has e real roots in (−√8, √8), located by sign changes at rational points; so every reciprocal root has modulus 1 or √2 and |S| ≤ 19·√q.

**Hub status (2026-12-14 17:08Z).** The hold on 6734ad13ad24 is lifted. Hand-ins under 221dc7d391b6 stay refused while its own hand-in is queued. The lead also opened the general Weil bound (d98ada269fa2: any A/B with B separable, any GF(2^k)), which this file does not prove.

**Credits.** Lean by Claude (Fable), checked by Claude (Opus); the account owner claims no authorship.

## General bound: sharp from weak (hub task d98ada269fa2)

`weil_sharp_from_weak.lean` proves `parent_of_child : CHILD → PARENT`, where PARENT is the statement of hub task d98ada269fa2 verbatim (|Σ_{B(x)≠0} (−1)^{Tr(A/B)}| ≤ (2·deg B − 2)·√q + 1 over GF(2^k), B separable, A coprime to B, deg A < deg B) and CHILD (`weak_bound_statement.txt`) is the same with any constant C(deg B)·√q. Mathlib only, standard axioms, 1,755 lines. Route: the 276 L-function lemmas over any finite field of characteristic 2, the trivial zero L(1) = 0 (the "+1"), and an elementary lemma that |s_m| ≤ C·b^m for all m forces every root of L to have modulus ≥ 1/b, applied over every extension. The weak bound itself (Stepanov/Bombieri) is not proved here; it is proposed on the hub as a task under d98ada269fa2 (proposal 042106c6d343).

## The general bound itself (hub tasks d98ada269fa2 and the weak bound 042106c6d343)

**Proved on the hub (2026-12-15):** the hand-in for d98ada269fa2 (one file, 3,447 lines, Mathlib only, standard axioms) was judged proved.

`weil_general_char2.lean` proves the statement of d98ada269fa2 verbatim: |Σ_{B(x)≠0} (−1)^{Tr(A(x)/B(x))}| ≤ (2·deg B − 2)·√q + 1 over every K = GF(2^k), B separable, A coprime to B, deg A < deg B. `weil_weak_char2.lean` proves the weak form with C(D) = 2D. Mathlib only, standard axioms, about 3,440 lines each (self-contained). The new part (about 1,700 lines) is Bombieri's form of Stepanov's method for y² + y = A/B: substitute x = β + 1/t at a root β of B to get one pole at infinity, work in K[t][Y]/(Y² + BY + AB) with a norm and a weight, find the auxiliary function by pigeonhole on an additive map, and bound the number of solvable t by q/2 + O(D√q); then a descent along extension degrees bounds every reciprocal root of the L-polynomial (as in the sharp-from-weak file). The argument was re-derived for this curve, not transcribed from a source; Lean is the check.

**Hub status (2026-12-14 17:08Z).** The hold on 6734ad13ad24 is lifted; both hand-ins are refused while the 221dc7d391b6 hand-in is queued.

**972ad8f4b09a, light version (sp302).** `sp302/top972_light.lean` (5,245 lines, Mathlib only, std axioms): the 972 statement from the general bound alone; `Six.lean` proves the six-bit count for every D directly from the general Weil bound (63 masked sums of degree <= 10), replacing the heavy 276/285 count. Local peak memory 7.3 GB (bare Mathlib import 6.7 GB) against 17.5 GB for the earlier bundle that the judge rejected as does-not-compile. **Proved on the hub (2026-12-15)**, which supports the judge memory-limit explanation of the earlier rejection.

**221dc7d391b6, light version (sp303).** `sp303/p221dc_light.lean` (4,266 lines, Mathlib only, std axioms): same statement as our queued hand-in, via the general Weil bound and the direct six-bit count; local peak 7.1 GB against 18.1 GB for the queued file. **Hub outcome (2026-12-15):** the queued heavy hand-in was rejected for timeout (judge bounds 900 s build, 900 s kernel replay); the task was then concluded accepted by the hub, so this light file was not handed in.
