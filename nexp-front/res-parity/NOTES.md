# 297: does L-pcx-042 exclude Res(⊕) as a verifier of hard tables?

Read 2026-12-14: PEqualNP/ProofComplexity/L042.lean and its Defs; Razborov, Annals of Mathematics 181
(2015), 415-472 (papers/razborov15/r.txt, pdftotext of the Annals PDF; sections 1, 2 and the definition in
section 8). Quotes as printed, superscripts written with ^. The calculation is by hand.

## 1. The hub row
"L-pcx-042: degree to size. A CNF of width `w` with no polynomial calculus refutation over `ZMod 2` of degree
`D` has only dag-like Res(⊕) refutations of at least `exp (D ^ 2 / (1024 v))` lines."
theorem L042: for a finite variable type V, a clause set F, a list π of linear clauses and w, D:
(∀ C ∈ F, C.card ≤ w) → 32 * w ≤ D → 32 ≤ D → IsLinRefutation F π → ¬ PCRefutable (cnfSystem F) D →
Real.exp ((D : ℝ)^2 / (1024 * (Fintype.card V : ℝ))) ≤ (π.length : ℝ).
So with v = |V|: the bound says something only when D^2 > 1024 v, and it is superpolynomial in the formula
size S only when D^2 / (1024 v) grows faster than log S. Also needed: clause width w <= D / 32.

## 2. What is known for the truth-table formulas
Razborov's formula: "denote by Circuit_t(f_n) an O(1)-CNF of size 2^O(n) encoding the description of a size-t
fan-in 2 Boolean circuit over the standard basis {¬, ∧, ∨} for computing f_n." Its variables (section 8)
include "y_av (a ∈ {0,1}^n, v ∈ [t]) − the Boolean value computed at the computational node v on the input
string a" and "y_aνv (a ∈ {0,1}^n, ν ∈ {1,2}, v ∈ [t])", so there are at least 3 t 2^n variables, plus
structure variables (Fanin, Type, InputType, InputVar_ν(v,i), INPUTVAR_ν(v,i), InputNode_ν(v,v'),
INPUTNODE_ν(v,v')), about 2 t^2 + O(t n) of them. So v is about 3 t 2^n, not s log s.
- "Theorem 2.13. Let f_n be any Boolean function in n variables, and let n^2 ≤ t ≤ 2^n. Then every
  Res(ε log t) refutation of Circuit_t(f_n) (ε > 0 a sufficiently small constant) must have size
  exp(t^Ω(1))."
- "Theorem 2.20. Let f_n be any Boolean function in n variables, n^2 ≤ t ≤ 2^n, and F be any field with
  char(F) ≠ 2. Then every PCR refutation of Circuit^⊕_t(f_n) over F must have size exp(t^Ω(1))."
  Size is "the number of different monomials". Circuit^⊕ also allows PARITY gates of fan-in 2.
- "All our lower bounds for Res(1) (= Resolution) generalize to PCR over any field F with char(F) ≠ 2."
  Footnote 3: "Here and in the rest of introduction we implicitly assume that char(F) ≠ 2."
- The paper's generator is the Nisan generator, "the partial case of the NW-generator in which all base
  functions must be linear mod 2"; over F2 such statements are linear systems, which is why characteristic 2
  is left out. For other generators it cites: "[AR03] ... the Nisan-Wigderson generator is hard for PC over
  any field" and "Results for resolution width and polynomial calculus degree are applicable to function
  generators stretching n bits to 2^(n^ε) bits." I did not read [AR03] or Krajicek's [Kra04].
So Razborov 2015 gives NO degree bound over F2 for Circuit_t(f_n): its polynomial-calculus results are size
bounds, for the parity-gate variant, in characteristic different from 2.

## 3. Do the parameters meet? No, whatever degree bound is proved
Degree upper bound (by hand). Circuit_t(f_n) has a resolution refutation of width O(t log(t n)), hence an
F2 polynomial calculus refutation of degree O(t log(t n)):
- a decision tree learns the encoded circuit from the structure variables. For each gate and each of its
  two inputs it reads O(1) type bits and finds the selected earlier gate or variable by binary search on
  the prefix variables INPUTNODE / INPUTVAR, with O(log t + log n) queries; if the answers are inconsistent
  it has found a falsified structure axiom. Total O(t log(t n)) queries.
- the learned circuit has size t, so it does not compute f_n (the formula is unsatisfiable); take an input
  a where it errs and read the 3t variables y_av, y_a1v, y_a2v for that one a. Some axiom is falsified.
- a decision tree of depth h for the falsified-clause search gives a resolution refutation of width at most
  h plus the clause width, and polynomial calculus degree is at most resolution width (standard facts,
  quoted from memory).
So any D with "no F2 PC refutation of degree D" has D <= c t log(t n) for a constant c.
Exponent of L-pcx-042: D^2 / (1024 v) <= c^2 t^2 log^2(t n) / (1024 * 3 t 2^n) = c^2 t log^2(t n) / (3072 * 2^n).
- For t = poly(n) (the case of interest: proving that a table needs superpolynomial circuits) the exponent
  tends to 0: the bound is exp(o(1)), i.e. one line.
- For the largest meaningful t, about 2^n / n, the exponent is O(n): at most 2^O(n) lines, polynomial in
  the formula size 2^O(n).
- A superpolynomial bound would need exponent >> n, i.e. D^2 >> n t 2^n; the available D^2 is at most
  t^2 log^2. Short by a factor of about n 2^n / (t log^2 t) in D^2: about 2^n / poly(n) for t = poly(n).
The cause is structural: the formula has about t 2^n variables, but it is refuted by a search over the
O(t log t) bits that describe the circuit, and L-pcx-042 divides D^2 by the number of all variables.

With the short encoding the assignment mentions (only the s log s description bits as variables) the other
hypothesis fails: the constraint "the circuit outputs f(a) on a" is then a CNF whose clauses mention up to
all v variables, so w is about v, while D <= v + O(1); 32 w <= D cannot hold.

## 4. Answer
L-pcx-042 with an F2 degree bound for tt formulas does not show that Res(⊕) lacks short proofs that a
table is hard, and cannot: for Razborov's encoding the conclusion is at most polynomial in the formula size
for every t, and trivial for t = poly(n). Res(⊕) is NOT excluded as a hard-table verifier by this route.
Also the cited source has no F2 degree bound to feed in. Whether Res(⊕) has short refutations of
Circuit_t(f_n) is left open by all of this; I found no statement either way.
