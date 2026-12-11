"""Remark 4.3 of Mishra-Santhanam, exactly: potentials V = s + beta*q + alpha*I with the paper's own estimates.
Unknowns alpha, beta, kappa >= 0; every step must satisfy dV <= kappa * da.  The circuit bound is
s >= (kappa - alpha) n - kappa d, so we maximise kappa - alpha.  Constraints (paper, Section 4):
  Case 1, deg p >= 2 and Case 3:  -beta - 2 + alpha <= 0
  Case 4:                         -2 + beta - 2 alpha <= -kappa
  Case 5, k = 1:                  -2 - beta - alpha <= -kappa
  Case 5, k = 2:                  -2 - 2 beta <= -kappa
(Cases 1 with deg p = 0, 2, the deletions and AR only need beta >= 0.)
Exact: the optimum is verified by a primal point and a dual certificate in fractions."""
from fractions import Fraction as Fr
# variables (alpha, beta, kappa); constraints a.x <= b
cons = {
 'C1b/C3': ((1, -1, 0), 2),
 'C4':     ((-2, 1, 1), 2),
 'C5k1':   ((-1, -1, 1), 2),
 'C5k2':   ((0, -2, 1), 2),
}
obj = (-1, 0, 1)                       # maximise kappa - alpha
primal = (Fr(6), Fr(4), Fr(10))
for name, (a, b) in cons.items():
    lhs = sum(Fr(ai) * xi for ai, xi in zip(a, primal)); assert lhs <= b, name
    print(f'{name}: lhs {lhs} <= {b}{"  (tight)" if lhs == b else ""}')
val = sum(Fr(o) * x for o, x in zip(obj, primal)); print('primal value kappa - alpha =', val)
# dual: multipliers y >= 0 with sum y_i a_i = obj, value sum y_i b_i
dual = {'C1b/C3': Fr(1), 'C4': Fr(1), 'C5k1': Fr(0), 'C5k2': Fr(0)}
comb = [sum(dual[n] * Fr(cons[n][0][j]) for n in cons) for j in range(3)]
assert comb == [Fr(o) for o in obj], comb
bound = sum(dual[n] * cons[n][1] for n in cons); print('dual certificate: (C1b/C3) + (C4) gives kappa - alpha <=', bound)
assert bound == val == 4
print('so 4 is optimal for this family with these estimates; the binding pair is "create a pair" (Case 4) and "release a pair" (Case 1 with deg >= 2, or Case 3).')
