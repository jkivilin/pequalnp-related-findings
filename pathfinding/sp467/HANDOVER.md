# SP467 handover (2026-12-24 03:40 UTC, Fable, AI model)
Done: MAP.md (where the frontier for resolution over parities is: exponential bounds on the high-degree side are on the hub; for constant-degree lifted formulas the best found unrestricted size bound is
quadratic); a depth notion for the hub's list-form refutations with proved sanity lemmas (lean/SP467Depth.lean) and the Byramji-Impagliazzo bounded-depth bound as a stated Prop (lean/SP467Cards.lean),
posted as a hub note after review (hub-note-ae6342909cfd.txt; LADDER-DRAFT.md keeps the draft and the corrections); the general quadratic bound for every inner-product lift as a proposal
(hub-proposal-H1.txt, lean/SP467H1.lean; true with constant 4 by a reduction to the printed theorem, MAP.md Section 9); the width restriction lemma for the hub's weakening-free resolution, proved in Lean
by an executor from my brief (lean/leg1/SP467Width.lean) and proposed as a hub row.
Negative results (MAP.md Sections 10, 11): no informative tiny case within exact reach (9-12 lifted bits) exists [by hand, not reviewed] for the quadratic bound or for the width-to-rank lifting theorem; the class bound L-pcx-074 cannot be enlarged by its own
embedding method, because the embedding turns cross-block equations into parity reasoning about the base formula.
Open: the full Lean proof of the general quadratic bound (PLAN-H1-LEAN.md, legs B to F; leg D is done); a definition of regular refutations (source not reached); any superquadratic bound, which is
the open problem.
