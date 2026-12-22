# SP423 PLAN (queue item 5): Lean for the block-recursion self-reduction of monoid products

2026-12-22 15:59 UTC, Fable (AI model). A plan for an executor (I plan and review). Not started.
A KNOWN result (Koucky 2009; Allender-Koucky; Chen-Tell, Theorem 19 with its proof, text in
side-project400_workdir/papers/ct.txt lines 952-1030, read). Nothing new is claimed; the aim is a
checked, self-contained statement for the findings repository. [per review] the hub library
has no circuit definitions with depth and wires, so this is NOT a hub hand-in.

## What the theorem says, and the abstraction
Chen-Tell: if the product of m elements of a monoid has circuits of depth d_0 and size m^k,
then for every eps > 0 it has circuits of depth d_1 d_0 with O(n^(1+eps)) wires, for a d_1 of
order k ln(1/eps). (First version of this plan, PLAN-v1.md, copied the formula for d_1 from the
text layer of the PDF as ceil(k ln((1+eps)/eps)) + 1; the small-case check below shows that with
that value alpha exceeds 1, so the transcription dropped something: the garbled line also
shows a factor (1 - 1/k) inside the logarithm. The plan no longer depends on their formula.) The proof uses the given circuits as black boxes on disjoint
blocks, layer by layer; correctness is associativity; the rest is arithmetic.
Lean abstraction (no circuit model): a "plan" is a tree. A leaf of arity m stands for one
copy of the given device on m consecutive elements and costs cost(m); a node applies a device
to the outputs of its children. Formally:
  inductive Plan | leaf (m : Nat) | node (children : List Plan)
  Plan.arity  : leaf m => m;  node cs => sum of arities
  Plan.cost (c : Nat -> Nat) : leaf m => c m;  node cs => c cs.length + sum of costs
  Plan.depth  : leaf => 1;  node cs => 1 + max of depths
  Plan.eval (M monoid) : List M -> M, defined by splitting the list along the children's
    arities and multiplying the children's values.
The executor may change the encoding (for example a balanced "blocks of equal size" recursion
on Nat instead of trees) if it makes the proofs shorter, but must keep the three theorems.

## Theorems
T1 (correctness; associativity). For every plan p and list L with L.length = p.arity,
   p.eval L = L.prod. (Mathlib: List.prod_flatten or the current name.)
T2 (arithmetic core, reals). For k >= 2 (natural) and eps > 0 (real), with alpha 1 = 0 and
   alpha (i+1) = (1+eps)/k + (1 - 1/k) alpha i:
   (a) alpha i = (1+eps)(1 - (1 - 1/k)^(i-1)) for i >= 1;
   (b) alpha i + k (alpha (i+1) - alpha i) = 1 + eps  (the layer exponent; an identity);
   (c) alpha is strictly increasing with limit 1 + eps > 1, so there is a first index D >= 2
       with alpha D >= 1; and D - 1 <= ceil(ln((1+eps)/eps) / ln(k/(k-1))) <= ceil(k ln((1+eps)/eps))
       (from (a): alpha i < 1 iff (1 - 1/k)^(i-1) > eps/(1+eps); and ln(k/(k-1)) >= 1/k).
   Small cases checked by hand/numerically before writing this [computed]: k = 2, eps = 1:
   alpha = 0, 1, 1.5, ..., D = 2 (one layer: the given circuit itself, n^2 = n^(1+eps) wires, as it
   should be); k = 3, eps = 1/4: alpha_4 = 0.880 < 1 <= alpha_5 = 1.003, D = 5, four layers; k = 4, eps = 1/10:
   D = 10; k = 2, eps = 1/100: D = 8. In all four D - 1 = ceil(ln((1+eps)/eps) / ln(k/(k-1))) and the
   largest layer exponent is 1 + eps.
   The construction uses layers 1 .. D-1 only, with exponents beta i = alpha i for i < D and
   beta D = 1 (the inputs themselves): layer i has about n^(beta i) devices, each on about
   n^(beta (i+1) - beta i) inputs, hence at most n^(beta i + k (beta (i+1) - beta i)) wires up to
   constants, and beta i + k (beta (i+1) - beta i) <= alpha i + k (alpha (i+1) - alpha i) = 1 + eps by (b),
   because beta (i+1) <= alpha (i+1). No separate bottom-layer estimate is needed.
T3 (the count). Let c : Nat -> Nat with c m <= m^k for all m >= 1 (k >= 2). For every real eps > 0
   there are a constant C and, for every n >= 1, a plan p of arity n and depth at most D - 1 (D as in
   T2(c))
   with p.cost c <= C * n^(1+eps) (real power). Ceilings as in Chen-Tell (layer i has
   ceil(n^(alpha i)) devices, each on at most ceil(n_(i+1)/n_i) inputs); the constant may depend on
   k and eps (and may be crude, for example via "ceil x <= 2x for x >= 1").
   If real exponents with ceilings prove too costly, the fallback is T3' for n of the form
   B^t with integer block sizes and a rational eps = 1/t; say exactly which was proved.
T4 (optional). The depth bound in closed form: D - 1 <= ceil(k ln((1+eps)/eps)), i.e. for depth
   budget t layers one may take eps with (1+eps)/eps = exp(t/k), eps = 1/(exp(t/k) - 1). State it
   only if it follows cleanly. Chen-Tell's displayed bound 2 e^2 exp(-d/(k d_0)) is NOT a target:
   their exact d_1 is unclear from my copy.

## What is NOT formalized (say so in the notes)
The bit encoding of monoid elements (Chen-Tell's l = ceil(log |Sigma|)) and their rounding to
multiples of l; the circuit class ("typical"); the promise and its removal (their Corollaries
21, 22); Corollary 20 (all large depths). The plan model counts one device per node and
charges it c(number of inputs): this is the wire count of the composed circuit when c is
the wire count of the given family, since blocks are disjoint.

## Rules
No sorry, no native_decide, standard axioms only (print axioms). Compile from
~/sources/pequalnp/pequalnp-proofs/lean with
  fate run --mem 10G --name sp423 -- nice $HOME/.elan/bin/lake env lean FILE
one compile at a time. Name theorems exactly in the notes; do not describe a theorem in words
more strongly than its Lean statement. Report measured time.

## Success, kill
Success: T1, T2, T3 compile (T4 optional). Partial results are reported theorem by theorem.
Kill for T3: after T1 and T2, if the ceiling bookkeeping in real exponents is still open,
deliver T1, T2 and T3' and state T3 as not done.
