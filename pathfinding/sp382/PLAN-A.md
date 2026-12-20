# SP382 option A: plan (written after the definitions check changed the question)

2026-12-20 15:08:08 UTC, Fable. Paper: Bjoerner-Goresky-MacPherson, arXiv 2205.14424v2 (papers/bgm; G n = line
n of bgm.txt). Definitions as used [cited]:
- Circuits (G 86-92): AND/OR gates of fan-in two and fan-out one, NOT free, so De Morgan
  formulas; CC = number of AND/OR gates = leaves - 1.
- PV (G 113-117): a_i = number of leaves on x_i; PV(Omega) = product of the a_i; PV(f) the
  minimum over formulas computing f; "a Boolean circuit is a tree if and only if PV = 1".
- (2.1) (G 119-120): CC(f) + 1 >= n PV(f)^(1/n) (AM-GM).
- Conjecture (2.2) (G 124-126): "Suppose the Boolean circuit Omega computes f. Then
  PV(Omega) >= gamma(f)." No restriction on n or f.
- beta(f) (3.1): sum over the 2^n vertices v of the total Betti number of
  (Sigma(f), R_v cap Sigma(f)), Sigma(f) the order complex of f^-1(1) in B_n.
- gamma(f) (4.1): total rational Betti number of Z(f), the union of the strata
  Z_x = {z in R^n : z_i != 0 iff x_i = 1} over nonzero x with f(x) = 1; f(0) plays no role.
  Theorem 4.3 gives gamma as a sum over J of relative Betti numbers.
Computation (tools/bgm.py, tools/fsize.py; correctness arguments in their docstrings):
gamma by two independent methods; beta from (3.1); PV from the table of all leaf vectors
of sum at most LMAX, with the sound lower bound min(PV_LMAX, LMAX - n + 2) where the exact
value is not reached; exact formula size by level-wise closure.
What changed: (2.2) is false as printed already at n = 1, so the experiment tests two
repairs of our own, each consistent with Theorem 1.1(5): R1: gamma(f) <= 2^n PV(f);
R2: PV(f) >= beta(f).
