# 272 step 2: what is proved toward the front 26ff15fe71bd, and what is missing

## Proved (Lean, Mathlib + PEqualNP.Defs only, standard axioms)

**A. Transfer** (`SP272/HardPrefix.lean`; needs nothing from 271):

```lean
theorem hard_prefix (L : Language Bool) (hL : L ∉ PPoly)
    (R : Set (List Bool × List Bool)) (a : ℕ)
    (spec : ∀ n : ℕ, 2 ≤ n → ∀ S : Finset (Fin n → Bool),
          (∀ y, y ∈ S ↔ List.ofFn y ∈ L) →
          ∃ x : List Bool, x.length = n+1 ∧
          (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ a) + a ∧ (x,w) ∈ R) ∧
          ∀ w : List Bool, (x,w) ∈ R → 2 ^ n ≤ w.length ∧
            ∃ U : Finset (Fin n → Bool), U ⊆ S ∧ S.card ≤ U.card ∧
              ∀ y, PEqualNP.MetaComplexity.tableFun n (w.take (2 ^ n)) y = true ↔ y ∈ U) :
    ∀ k N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ x : List Bool, x.length = n + 1 ∧
      (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ a) + a ∧ (x, w) ∈ R) ∧
      ∀ w : List Bool, (x, w) ∈ R → 2 ^ n ≤ w.length ∧
        ¬ PEqualNP.MetaComplexity.HasCircuitSize n
          (PEqualNP.MetaComplexity.tableFun n (w.take (2 ^ n))) (n ^ k)
```

**B. Corollary with the census verifier** (`handin/nexp_hard_prefix.lean`):

```lean
theorem SP272.nexp_hard_prefix :
    ∀ L : Language Bool, L ∈ PEqualNP.Library.NEXP → L ∉ PEqualNP.CircuitLowerBounds.PPoly →
    ∃ (R : Set (List Bool × List Bool)) (a : ℕ),
    PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R ∧
    ∀ k N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ x : List Bool, x.length = n + 1 ∧
      (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ a) + a ∧ (x, w) ∈ R) ∧
      ∀ w : List Bool, (x, w) ∈ R → 2 ^ n ≤ w.length ∧
        ¬ PEqualNP.MetaComplexity.HasCircuitSize n
          (PEqualNP.MetaComplexity.tableFun n (w.take (2 ^ n))) (n ^ k)
```

**C. Whole tables, verifier polynomial in the table length** (`SP272/Advice.lean`, `handin/nexp_hard_tables.lean`):

```lean
theorem nexp_hard_tables :
    ∀ L : Language Bool, L ∈ PEqualNP.Library.NEXP → L ∉ PEqualNP.CircuitLowerBounds.PPoly →
    ∃ R' : Set (List Bool × List Bool),
    PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R' ∧
    ∀ j N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ x : List Bool, x.length ≤ m ∧
      (∃ T : List Bool, (x, T) ∈ R') ∧
      ∀ T : List Bool, (x, T) ∈ R' → T.length = 2 ^ m ∧
        ¬ PEqualNP.MetaComplexity.HasCircuitSize m (PEqualNP.MetaComplexity.tableFun m T) (m ^ j)
```

Supporting lemmas: `SP272.exists_circuit` (every language has a fan-in-two circuit at every length; replaces the
use of 07f19fc6fd4e), `SP272.prefix_circuit` (a circuit with s gates for a table on m inputs gives one with
s + (m - n) gates for its first 2^n bits), `SP272.census_complete_pad`, `SP272.lenS_iff`, `SP272.Rt_polyTime`.

## Which part of the front this is
The front asks for one closed statement: a verifier, polynomial in the table length, accepting some table at
unboundedly many n, every accepted table needing more than n^k gates for each k, puts a NEXP language outside
PPoly. That is the forward direction. C is its converse **with advice**: from a NEXP language outside PPoly it
builds a polynomial-time relation R' on (advice, table) with, for every j, arbitrarily large m at which some
advice of at most m bits has an accepted table and all tables accepted with that advice have length 2^m and
need more than m^j gates. The gap named in the brief (R's transcripts are longer than the table) is closed by
C: the padded transcript is itself the table.

## What is missing
1. **Advice.** The census x (n + 1 bits, where m = (n+1)^(k+2) + k + 2) is not computed. With a census that is
   too small the relation accepts tables of proper subsets of the slice, which can be easy. So C does not give
   a verifier of tables alone. Removing the advice is known on paper: Williams, Natural Proofs versus Derandomization (SICOMP 2016), Theorem 1.2, has no advice, using zero-padded tables of any length; transferring it here needs a packaging step from arbitrary lengths to 2^m, not written.
2. **Quantifier shape.** C says: for each j, infinitely many m. The front's wording "every accepted table
   needing more than n^k gates for each k" at "unboundedly many n" reads the same way if "for each k" is
   outermost; if the front wants one infinite set of n good for all k at once, C does not give it.
3. **Forward direction with advice.** For an "if and only if" the forward direction must accept an
   advice-taking verifier. The natural proof pads the advice to an input of length m and applies the easy
   witness lemma (250adfa58a66) to the relation {(x, T)}. I have not written or checked this.

## A split-sized statement of the missing step for our Lean (not formalised; on paper see Williams 2016, Theorem 1.2)
"Advice removal": for every polynomial-time R' and every j, if at arbitrarily large m some x of at most m bits
has an accepted table and all its accepted tables have length 2^m and need more than m^j gates, then there is
a polynomial-time language V of tables alone accepting some table of length 2^m at arbitrarily large m, all of
them needing more than m^j gates. The obvious attempt, V = {T | some x has (x, T) in R'}, is in NP in the
table length rather than P, and also accepts tables for bad x.

## Step 4 (added): the forward direction with advice, conditional on the easy witness lemma
`SP272/Forward.lean` (first compile), `handin/front_iff.lean` (7,135 lines, compiled standalone, standard axioms).
The easy witness lemma is **not** available in proved form: 250adfa58a66 is settled by splits, and each of its
four splits has an open piece (read from the record on 2026-12-14). `SP272.EWStatement` is the statement of the
open piece 56b21a0a393f, verbatim (checked by script), taken as a hypothesis.

```lean
theorem forward (hEW : EWStatement) (R' : Set (List Bool × List Bool))
    (hV : HardTableVerifier R') :
    ¬ PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly
```

```lean
theorem front_iff (hEW : EWStatement) :
    (∃ L : Language Bool, L ∈ PEqualNP.Library.NEXP ∧ L ∉ PEqualNP.CircuitLowerBounds.PPoly) ↔
    ∃ R' : Set (List Bool × List Bool),
      PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R' ∧
      ∀ j N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ x : List Bool, x.length ≤ m ∧
        (∃ T : List Bool, (x, T) ∈ R') ∧
        ∀ T : List Bool, (x, T) ∈ R' → T.length = 2 ^ m ∧
          ¬ PEqualNP.MetaComplexity.HasCircuitSize m (PEqualNP.MetaComplexity.tableFun m T) (m ^ j)
```

`HardTableVerifier R'` is the conjunction written out in `front_iff`. Item 3 of "What is missing" above is
thereby done conditionally; items 1 (advice) and 2 (quantifier shape) stand.
