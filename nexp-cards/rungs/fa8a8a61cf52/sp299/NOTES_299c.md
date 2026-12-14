# 299c: does an additive-seed generator for Z6-valued products on unknown disjoint blocks exist in print?

Read 2026-12-14 (pdftotext of ECCC PDFs; quotes as printed, superscripts flattened by the conversion written
out). Time spent well under the hour. Answer: no, not in these three papers; the 2025 paper names the missing
step as an open question.

## The three papers
1. Lee and Viola, "Pseudorandom bits for non-commutative programs", ECCC TR25-071 (papers/lv25).
   - "Definition 3 (Block-product with spill). A function f : {0,1}^n -> G is computable by a w-block product
     with l terms and a spill of q bits, written as (l, w, q)-product, over a group G if there exist l + 1
     disjoint subsets I_0, I_1, ..., I_l ⊆ [n], where |I_0| <= q and |I_i| <= w for each i ∈ [l] such that
     f(x) = prod_{i=1}^{l} g_i^{f_i(x_{I_i})} for some group elements g_i ∈ G, functions
     f_i : {0,1}^{I_i} -> {0,1}."   The exponents f_i are BOOLEAN.
   - "Corollary 11. Let G be either a commutative group, or a Dedekind 2-group, that is, G = Q8 × Z2^t for
     some t. There is an explicit PRG that ε-fools (l, w, 0)-block products over G with seed length
     c_G (w + log(l/ε)) log^c (w + log(ln/ε))."   Additive, and Z6 is commutative.
   - "Theorem 5. Let G be a p-group. There is an explicit pseudorandom generator that fools programs of
     length n over G in any order, with seed length c_G log(n/ε)."
   - Open, in the authors' words (section 1.2): "Can we extend our reduction to block products where instead
     of g^f for Boolean f we more generally have g^f replaced by a function with range G?"
   - Also: "optimal seed length c log(n/ε) ... is still not available even for Z6".
2. Lee and Viola, "More on bounded independence plus noise: Pseudorandom generators for read-once
   polynomials", ECCC TR17-167, revision of April 5, 2018 (papers/lv17). Product tests there have range the
   complex unit disk.
   - "Theorem 3. There exists an explicit generator ... that fools any product test with k functions of input
     length n with error ε and seed length O~(n + log k) log(1/ε) log(k/ε) = n log^O(1) (m/ε)."
   - "Definition 4 (Nice product tests). A product test as in Definition 2 is nice if each function f_i
     outputs constant values."  "Theorem 5. There exists an explicit generator ... that fools any nice
     product test with k functions of input length n with error ε and seed length
     O~(n + log(k/ε)) log(1/ε)."
3. Haramaty, Lee, Viola, "Bounded independence plus noise fools products", ECCC TR16-169 (papers/hlv16):
   product tests with range [-1,1] in the abstract; seeds "2n + O~(k^2 log(1/ε))" and
   "O(n) + O~(sqrt(nk) log 1/ε)". At least k^2 or sqrt(nk): useless here (k is up to N).

## Match against the read-once case
After Lemma A the read-once functions are products over disjoint blocks of at most w bits of factors
om^(<v_I, x_I>) (-1)^(t(x_I)), with error eps = 3^(-r)/4.
- LV25 Corollary 11 does not apply: the factor on a test block takes up to six values, so it is not
  g^(Boolean). Writing it as a product of several g^(Boolean) on the same block breaks disjointness. The
  bits outside all test blocks are fine (single-bit blocks with exponent x_j). This is the paper's own
  open question quoted above.
- Does "Z2 and Z3 separately" combine? No: the sign and the phase are functions of the same block, so the
  product is not a block product over Z2 times a block product over Z3 on disjoint blocks; a generator
  fooling each marginal says nothing about the joint Z6 value. Expanding the sign in MOD 3 characters makes
  every factor a pure phase but costs L1 mass (5/3) per test, the original difficulty.
- LV17 Theorem 5 applies (6th roots of unity are constant values): seed O~(w + log(N/eps)) log(1/eps), about
  (w + r) r up to lower-order factors. That is the best seed I can cite: the product bound plus r^2.
So the read-once case stays open for delta <= 1/2. The missing statement is exactly "Corollary 11 of LV25
for block functions with range G = Z6".
