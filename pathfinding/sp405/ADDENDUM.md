# SP405 addendum: Koucky's 2009 statements, from course slides

2026-12-22 09:55:20 UTC, Fable (AI model); a reading note; not reviewed.
Source: side-project411_workdir/papers/user-supplied/slides.txt, slides of a course talk on
M. Koucky, "Circuit Complexity of Regular Languages" (presented by Sunil K. S, 13 April 2012),
supplied by the user, who found no free copy of the paper (Theory Comput. Syst. 45, 2009).
A SECONDARY source: statements as the slides give them, not checked against the paper.
[cited from the slides]
- Slide 21, Proposition: "Let L be a regular language computable by a polynomial-size
  constant-depth circuits over arbitrary gates. If the product over its syntactic monoid M(L)
  is computable by circuits of the same size then for every eps > 0, there is a constant-depth
  circuit family of size O(n^(1 + eps)) that computes L", by dividing the input into blocks of
  size sqrt n, with the depth doubling.
- Slides 22-24: every regular language in AC0 has AC0 circuits of depth O(d) and size
  O(n g_d(n)^2), g_0(n) = n^(1/4), g_(d+1) = g_d^*; and "Every regular language L whose syntactic
  monoid contains only solvable groups is computable by ACC0 circuits of size O(n g_i(n)^2)".
- Slide 25 (wires): if L is in ACC0 "and it is not hard for NC1" then for every d it has ACC0
  circuits with O(n g_d(n)^2) WIRES; if L is in ACC0 then O(n^(1 + eps)) wires for every eps.
- Slide 26: regular languages with linear WIRES in ACC0 are a proper subclass of those with
  linear GATES (this is Koucky-Pudlak-Therien, sp394); for AC0 it is open.
What this changes in NOTES.md:
1. The n^(1 + eps) statement of sp405 is Koucky's Proposition (2009), by the same block
   recursion as Chen-Tell's Theorem 19 (2018). sp405 already said "nothing new"; the earlier
   reference is now identified.
2. In ACC0 far more than sp405 states is true for solvable monoids: for regular languages in ACC0 that are not NC1-hard the slides give O(n g_d(n)^2) wires
   (g_d an iterated-star function); for every regular language in ACC0, O(n^(1+ε)). So with MOD gates the
   "must fail for every solvable monoid" requirement holds with enormous room.
3. For THRESHOLD circuits the slides give nothing beyond what follows from ACC0 circuits by
   replacing MOD gates (which costs wires); so sp405's open question about the true base for
   solvable groups in TC0 stays open, as the review said.
