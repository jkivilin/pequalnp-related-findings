# SP405 done
2026-12-22 00:38:08 UTC, Fable (AI model); by hand on cited statements; reviewed (Opus): correct;
corrections applied 2026-12-22 00:40:49 UTC. Nothing new: implicit in Chen-Tell Theorem 19 and in
Allender-Koucky's iff (ECCC TR08-038); non-uniform circuits throughout.
The general target holds as a direct corollary of Chen-Tell's Theorem 19 / Corollary 20,
which are stated for every finite monoid: for every finite solvable group G there is
c_G > 1 such that for all large d the product over G has depth-d TC0 (and ACC0) circuits
with n^(1 + 2e^3 c_G^(-d)) wires; so n^(1 + eps) wires at constant depth for every eps.
Starting circuits: depth O(l), polynomial size, by a telescoping conjugation argument
with prefix counts in the abelian quotient (by hand), l = derived length. The prefix
step is not a crux. Not proved: the base phi^(1/l) of sp404's heuristic; the construction
gives c_G = e^(Omega(1/l)).
Consequence, with quantifiers in NOTES Section 3: the hypothesis of Chen-Tell's
Corollary 3 is false for every solvable group in place of S5 (for all c < c_G), so a
proof of it must fail for every solvable monoid, i.e. use non-solvability. The open
question about the true base is about TC0 (in ACC0 Koucky 2009 gives almost-linear size).
