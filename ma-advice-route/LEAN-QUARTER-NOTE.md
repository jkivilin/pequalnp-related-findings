# A Lean proof of the quarter lemma for light points (working note)

Written 2026-12-12 19:52. Nothing was posted. For pjscruggs's request in 20346547, first paragraph.

## Result

**Proved in Lean, no `sorry`, no `native_decide`.**
- File: `side-project190_workdir/lean/Quarter.lean` (417 lines, one file, `import Mathlib`).
- Lean 4.36.0 with the Mathlib of `~/sources/pequalnp/pequalnp-proofs/lean`.
- Compiled under fate with `-DwarningAsError=true`: exit 0, no warnings.
- `#print axioms` for both theorems: `propext`, `Classical.choice`, `Quot.sound` only.
- How to compile:
  `cd ~/sources/pequalnp/pequalnp-proofs/lean; LP=$(lake env printenv LEAN_PATH); env LEAN_PATH="$LP" lean -DwarningAsError=true <path>/Quarter.lean`

## The two theorems

Points of the cube {0,1}^R are represented by their supports, `Finset (Fin R)`.

```lean
theorem QuarterLemma.light_points_quarter {R : ℕ}
    (W : Finset (Finset (Fin R))) (I : Finset (Fin R)) (h k j : ℕ)
    (hdeg : ∀ S : Finset (Fin R), S.card < h → Even (W.filter fun x => S ⊆ x).card)
    (hW : W.card ≤ 2 ^ k)
    (hT : 2 ^ (k + 2 + 2 * j) ≤ 2 ^ h * (W.filter fun x => x ⊆ I).card) :
    4 * ((W.filter fun x => x ⊆ I).filter fun x => x.card ≤ j).card
      ≤ 3 * (W.filter fun x => x ⊆ I).card

theorem QuarterLemma.light_points_quarter_poly {R : ℕ}
    (f : MvPolynomial (Fin R) (ZMod 2)) (I : Finset (Fin R)) (h k j : ℕ)
    (hh : h ≤ R) (hf : f.totalDegree ≤ R - h)
    (hW : (Finset.univ.filter fun x : Finset (Fin R) => MvPolynomial.eval (pt x) f = 1).card ≤ 2 ^ k)
    (hT : 2 ^ (k + 2 + 2 * j) ≤ 2 ^ h *
      ((Finset.univ.filter fun x : Finset (Fin R) => MvPolynomial.eval (pt x) f = 1).filter
        fun x => x ⊆ I).card) :
    4 * (((Finset.univ.filter fun x : Finset (Fin R) => MvPolynomial.eval (pt x) f = 1).filter
        fun x => x ⊆ I).filter fun x => x.card ≤ j).card
      ≤ 3 * ((Finset.univ.filter fun x : Finset (Fin R) => MvPolynomial.eval (pt x) f = 1).filter
        fun x => x ⊆ I).card
```
where `pt x : Fin R → ZMod 2` is the 0/1 point with support x (`fun i => if i ∈ x then 1 else 0`).

## Mapping to their statement

| theirs | Lean |
|---|---|
| a point x of the cube, its Hamming weight | `x : Finset (Fin R)` (the support), `x.card` |
| W, the support of a binary polynomial f of degree ≤ R − h | second theorem: `univ.filter (eval (pt x) f = 1)` with `f.totalDegree ≤ R - h` and `h ≤ R`. First theorem: any W whose "monomial parities" of degree < h are even (`hdeg`), which is what a degree bound means for a support and is all the proof uses |
| \|W\| ≤ 2^k | `hW` |
| the section T: points of W that are zero off I | `W.filter fun x => x ⊆ I` |
| c = k − h and 2^(c+1+2j) ≤ \|T\|/2 | `hT : 2 ^ (k + 2 + 2 * j) ≤ 2 ^ h * |T|`, the same inequality multiplied by 2^(h+1), so that no subtraction or division of naturals occurs (and h ≤ k need not be assumed) |
| at most 3\|T\|/4 points of T have weight ≤ j | `4 * #{x ∈ T | x.card ≤ j} ≤ 3 * |T|` |

Notes on faithfulness:
- The statement is for one fixed R, with arbitrary I, h, k, j; nothing asymptotic.
- "Weight at most j" is non-strict, as in their wording.
- `hdeg` is implied by the degree bound (lemma `even_card_of_totalDegree`, proved in the
  file). I did not prove the converse, which the lemma does not need.
- The greedy basis does not appear anywhere, as they wanted.

## How the proof goes (all in the file)

1. `par_filter`, `orth_filter`: restricting to the points where a linear test (the parity of
   \|U ∩ x\|) vanishes lowers by one the degree up to which monomial parities vanish.
2. `exists_test`: averaging over all U disjoint from I, by an involution: some test keeps
   at most half of any set of points none of which lies inside I. No probability.
3. `exists_tests`: c tests in a row; points inside I always survive.
4. `two_mul_light_le`: the 0/1 matrix M (light points × survivors, entry "A ⊆ x") has
   M·Mᵀ = 0 and independent rows (triangular by weight), so 2·rank ≤ number of survivors
   (`Matrix.rank_add_rank_le_card_of_mul_eq_zero`, `Matrix.rank_transpose`).
5. `light_points_quarter`: arithmetic. The hypotheses give 2j + 2 ≤ h; take c = h − 1 − 2j.
6. `cube_sum_eq_zero`, `even_card_of_totalDegree`: a polynomial of total degree < R sums to 0
   over the cube; applied to f·∏_(i∈S) X_i this gives `hdeg`.

## Sanity test of the statement (not part of the proof)

`sanity.py` (under fate): supports of random polynomials of degree ≤ R − h, XORs of flats
and coordinate flats on 8 to 10 bits; all coordinate sets I; all j and two values
of k. The parity form of the degree hypothesis held in all 8,570 checks. Of 599,122
(W, I, k, j) cases, 14,182 satisfy the hypotheses, and the conclusion holds in all of
them (largest light fraction seen 0.344, bound 0.75). So the hypotheses are not
vacuous and the statement is not obviously mis-scaled.

## Not done

- The coordinator will compile the file independently before anything is posted.
- The doubling step and the iteration of 20346437 are not formalised; only this lemma
  was requested.
