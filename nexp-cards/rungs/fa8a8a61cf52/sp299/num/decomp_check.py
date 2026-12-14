#!/usr/bin/env python3
"""Check of the character decomposition used in side project 299 (card fa8a8a61cf52), on small random cases.

x in {0,1}^N, tests t_i(x) = [<U_i, V x> + <E_i, x> + b_i in A_i] over F_3, f = XOR_i t_i.
For z in F_3^r put G_z(x) = XOR_i [<U_i, z> + <E_i, x> + b_i in A_i]  (no low-rank part),
H_g(x) = 3^-r sum_z w^(-<g,z>) (-1)^G_z(x).  Claims checked for every x:
  (1) (-1)^f(x) = sum_g H_g(x) w^(<g V, x>);      (2) sum_g |H_g(x)|^2 = 1.
Also, for a random multiset D of points: the error of D on f is at most the sum over g of the errors of D on
the functions w^(<gV,x>) (-1)^G_z(x) averaged over z (triangle inequality), reported as two numbers.
Self-contained; run with python3 -I.
"""
import cmath, itertools, random
W = cmath.exp(2j * cmath.pi / 3)
def run(seed, N, r, m, wmax):
    rng = random.Random(seed)
    V = [[rng.randrange(3) for _ in range(N)] for _ in range(r)]
    U = [[rng.randrange(3) for _ in range(r)] for _ in range(m)]
    E = []
    for _ in range(m):
        row = [0] * N
        for j in rng.sample(range(N), wmax): row[j] = rng.randrange(1, 3)
        E.append(row)
    b = [rng.randrange(3) for _ in range(m)]
    A = [set(rng.sample(range(3), rng.randrange(1, 3))) for _ in range(m)]
    xs = list(itertools.product((0, 1), repeat=N))
    zs = list(itertools.product(range(3), repeat=r))
    def dot(a, c): return sum(p * q for p, q in zip(a, c)) % 3
    def G(z, x): return sum((dot(U[i], z) + dot(E[i], x) + b[i]) % 3 in A[i] for i in range(m)) % 2
    def f(x): return G(tuple(dot(V[j], x) for j in range(r)), x)
    gV = {g: [sum(g[j] * V[j][c] for j in range(r)) % 3 for c in range(N)] for g in zs}
    e1 = e2 = 0.0
    Hs = {}
    for x in xs:
        H = {g: sum(W ** (-dot(g, z)) * (-1) ** G(z, x) for z in zs) / 3 ** r for g in zs}
        Hs[x] = H
        e1 = max(e1, abs((-1) ** f(x) - sum(H[g] * W ** dot(gV[g], x) for g in zs)))
        e2 = max(e2, abs(sum(abs(H[g]) ** 2 for g in zs) - 1))
    D = [rng.choice(xs) for _ in range(40)]
    def ex(fun, pts): return sum(fun(x) for x in pts) / len(pts)
    lhs = abs(ex(lambda x: (-1) ** f(x), D) - ex(lambda x: (-1) ** f(x), xs))
    rhs = 0.0
    for g in zs:
        rhs += sum(abs(ex(lambda x: W ** dot(gV[g], x) * (-1) ** G(z, x), D)
                       - ex(lambda x: W ** dot(gV[g], x) * (-1) ** G(z, x), xs)) for z in zs) / 3 ** r
    return e1, e2, lhs, rhs
for seed, (N, r, m, w) in enumerate([(6, 1, 4, 2), (7, 2, 5, 2), (8, 2, 6, 3), (8, 3, 5, 2), (9, 2, 7, 3)]):
    e1, e2, lhs, rhs = run(seed, N, r, m, w)
    print(f"N={N} r={r} tests={m} width={w}: max identity error {e1:.2e}, max Parseval error {e2:.2e}, "
          f"error on f {lhs:.4f} <= bound {rhs:.4f}: {lhs <= rhs + 1e-9}")
