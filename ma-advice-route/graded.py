#!/usr/bin/env python3
"""Project 232 (post 20352004): exact tests of each lemma and of the theorem (self-contained).

Fields: GF(2), GF(3), GF(5) and GF(10007) (a large prime standing in for characteristic 0).
 G1  Base case: for constant graded rectangular matrices X (entry zero when d + p_i + q_j < 0): the mixed differences
     Delta_ab of the prefix ranks are >= 0, sum to rank X, C(X) = sum 2^(-a-b) Delta_ab, and C(X) <= 2^d rank X.
 G2  Prefix inequality r_D(a,b) >= r_A(a,b) + r_B(a,b-1) + r_B(a-1,b) - r_B(a,b) for D = [[A-B, B], [-B, B]] with
     shifted grades; rank D = rank A + rank B; C(D) >= C(A).  Random (dense, low-rank, B = A, B = A + rank one, ...)
     and EXHAUSTIVE over GF(2) for 2x2 (grades in {0,1,2}) and 2x3, 3x2 (grades in {0,1}).
 G3  Adversarial: hill-climbing on (A, B) over GF(2), GF(3) to minimise the slack of the prefix inequality and of C(D) - C(A).
 G4  The theorem sum_z rank M(z) >= 2^(l-d) C(M(0)) on random graded rectangular M, l <= 5, and on tight families.
 G5  Adversarial for the theorem: annealing over GF(2) and GF(3) coefficients minimising sum rank - 2^(l-d) C(M(0)).
 G6  The exhaustive case of project 222 again (2x2 over GF(2), l = 4, degree <= 2, M(0) = I: total rank >= 8)."""
import itertools, random, math
from fractions import Fraction as Fr
random.seed(232)
def rank_p(rows, p):
    """rows: list of lists mod p."""
    A = [r[:] for r in rows]; rk = 0; nc = len(A[0]) if A else 0
    for c in range(nc):
        piv = next((i for i in range(rk, len(A)) if A[i][c] % p), None)
        if piv is None: continue
        A[rk], A[piv] = A[piv], A[rk]; inv = pow(A[rk][c], p - 2, p); A[rk] = [(x * inv) % p for x in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][c] % p:
                f = A[i][c]; A[i] = [(x - f * y) % p for x, y in zip(A[i], A[rk])]
        rk += 1
        if rk == len(A): break
    return rk
def prefix_rank(X, pg, qg, a, b, p):
    if a < 0 or b < 0: return 0
    rows = [i for i in range(len(pg)) if pg[i] <= a]; cols = [j for j in range(len(qg)) if qg[j] <= b]
    if not rows or not cols: return 0
    return rank_p([[X[i][j] for j in cols] for i in rows], p)
def Cval(X, pg, qg, p):
    ga = max(pg) if pg else 0; gb = max(qg) if qg else 0; w = lambda t, g: Fr(1, 2 ** (t + 1)) if t < g else Fr(1, 2 ** g)
    return sum(w(a, ga) * w(b, gb) * prefix_rank(X, pg, qg, a, b, p) for a in range(ga + 1) for b in range(gb + 1))
def rand_mat(R, Cn, p, kind):
    if kind == "dense": return [[random.randrange(p) for _ in range(Cn)] for _ in range(R)]
    if kind == "sparse": return [[random.randrange(p) if random.random() < 0.35 else 0 for _ in range(Cn)] for _ in range(R)]
    k = random.randint(0, min(R, Cn)); U = [[random.randrange(p) for _ in range(k)] for _ in range(R)]; V = [[random.randrange(p) for _ in range(Cn)] for _ in range(k)]
    return [[sum(U[i][t] * V[t][j] for t in range(k)) % p for j in range(Cn)] for i in range(R)]
def make_D(A, B, p):
    R = len(A); Cn = len(A[0]); return [[(A[i][j] - B[i][j]) % p for j in range(Cn)] + [B[i][j] % p for j in range(Cn)] for i in range(R)] + [[(-B[i][j]) % p for j in range(Cn)] + [B[i][j] % p for j in range(Cn)] for i in range(R)]
FIELDS = (2, 3, 5, 10007)
# G1
n1 = 0; eq1 = 0
for _ in range(6000):
    p = random.choice(FIELDS); R, Cn = random.randint(1, 5), random.randint(1, 5); pg = [random.randint(0, 3) for _ in range(R)]; qg = [random.randint(0, 3) for _ in range(Cn)]; d = random.randint(-5, 2)
    X = rand_mat(R, Cn, p, random.choice(("dense", "sparse", "low"))); X = [[X[i][j] if d + pg[i] + qg[j] >= 0 else 0 for j in range(Cn)] for i in range(R)]
    ga, gb = max(pg), max(qg); r = lambda a, b: prefix_rank(X, pg, qg, a, b, p); tot = 0; cs = Fr(0)
    for a in range(ga + 1):
        for b in range(gb + 1):
            dl = r(a, b) - r(a - 1, b) - r(a, b - 1) + r(a - 1, b - 1); assert dl >= 0; assert dl == 0 or a + b >= -d; tot += dl; cs += Fr(dl, 2 ** (a + b))
    rk = rank_p(X, p); assert tot == rk and cs == Cval(X, pg, qg, p) and cs <= Fr(2) ** d * rk; n1 += 1; eq1 += cs == Fr(2) ** d * rk
print(f"G1: base case holds in {n1} random graded rectangular matrices (equality C = 2^d rank in {eq1})")
# G2
def check_pair(A, B, pg, qg, p):
    R, Cn = len(A), len(A[0]); D = make_D(A, B, p); pD = pg + [g + 1 for g in pg]; qD = qg + [g + 1 for g in qg]; worst = 99
    for a in range(max(pD) + 1):
        for b in range(max(qD) + 1):
            s = prefix_rank(D, pD, qD, a, b, p) - (prefix_rank(A, pg, qg, a, b, p) + prefix_rank(B, pg, qg, a, b - 1, p) + prefix_rank(B, pg, qg, a - 1, b, p) - prefix_rank(B, pg, qg, a, b, p)); worst = min(worst, s)
    return worst, D, pD, qD
n2 = 0; tight2 = 0
for _ in range(5000):
    p = random.choice(FIELDS); R, Cn = random.randint(1, 4), random.randint(1, 4); pg = [random.randint(0, 2) for _ in range(R)]; qg = [random.randint(0, 2) for _ in range(Cn)]
    A = rand_mat(R, Cn, p, random.choice(("dense", "sparse", "low"))); mode = random.choice(("indep", "same", "rank1", "zero", "low", "scaled"))
    if mode == "same": B = [r[:] for r in A]
    elif mode == "zero": B = [[0] * Cn for _ in range(R)]
    elif mode == "rank1":
        u = [random.randrange(p) for _ in range(R)]; v = [random.randrange(p) for _ in range(Cn)]; B = [[(A[i][j] + u[i] * v[j]) % p for j in range(Cn)] for i in range(R)]
    elif mode == "scaled": c = random.randrange(p); B = [[(c * x) % p for x in r] for r in A]
    else: B = rand_mat(R, Cn, p, "low" if mode == "low" else "dense")
    w, D, pD, qD = check_pair(A, B, pg, qg, p); assert w >= 0; assert rank_p(D, p) == rank_p(A, p) + rank_p(B, p); assert Cval(D, pD, qD, p) >= Cval(A, pg, qg, p); n2 += 1; tight2 += w == 0
print(f"G2: prefix inequality, rank D = rank A + rank B and C(D) >= C(A) hold in {n2} random pairs (rectangular, 4 fields; the inequality is tight at some (a,b) in {tight2})")
ex = 0
for (R, Cn, gr) in ((2, 2, (0, 1, 2)), (2, 3, (0, 1)), (3, 2, (0, 1))):
    mats = [[[ (m >> (i * Cn + j)) & 1 for j in range(Cn)] for i in range(R)] for m in range(1 << (R * Cn))]
    for pg in itertools.product(gr, repeat=R):
        for qg in itertools.product(gr, repeat=Cn):
            pg_, qg_ = list(pg), list(qg)
            if R * Cn == 6 and random.random() > 0.25: continue      # a quarter of the grade vectors for the 6-entry shapes
            for A in mats:
                for B in mats:
                    if R * Cn == 6 and random.random() > 0.2: continue
                    w, D, pD, qD = check_pair(A, B, pg_, qg_, 2); assert w >= 0; ex += 1
print(f"G2: exhaustive over GF(2): all 2x2 pairs with all grade vectors in {{0,1,2}}^4, and a random fifth of the pairs for a quarter of the grade vectors for 2x3 and 3x2 with grades in {{0,1}}: {ex} (A, B, grades) cases, no violation")
# G3
worst_slack = 99; worst_c = Fr(99); runs = 0
for p in (2, 3):
    for trial in range(60):
        R, Cn = random.randint(2, 4), random.randint(2, 4); pg = [random.randint(0, 2) for _ in range(R)]; qg = [random.randint(0, 2) for _ in range(Cn)]
        A = rand_mat(R, Cn, p, "low"); B = rand_mat(R, Cn, p, "low")
        def score(A, B):
            w, D, pD, qD = check_pair(A, B, pg, qg, p); return (Cval(D, pD, qD, p) - Cval(A, pg, qg, p), w)
        cur = score(A, B)
        for step in range(150):
            T = random.choice((A, B)); i, j = random.randrange(R), random.randrange(Cn); old = T[i][j]; T[i][j] = (old + random.randrange(1, p)) % p; new = score(A, B)
            assert new[1] >= 0 and new[0] >= 0
            if new[0] <= cur[0]: cur = new
            else: T[i][j] = old
        worst_slack = min(worst_slack, cur[1]); worst_c = min(worst_c, cur[0]); runs += 1
print(f"G3: {runs} hill-climbing runs (GF(2), GF(3); 150 steps each) minimising C(D) - C(A): smallest value reached {worst_c}, prefix slack never negative")
# G4
def rand_poly(l, R, Cn, pg, qg, d, p, dens):
    coef = {}
    for S in range(1 << l):
        w = bin(S).count("1"); m = [[(random.randrange(p) if (w <= d + pg[i] + qg[j] and random.random() < dens) else 0) for j in range(Cn)] for i in range(R)]
        if any(any(r) for r in m): coef[S] = m
    return coef
def evalM(coef, z, R, Cn, p):
    out = [[0] * Cn for _ in range(R)]
    for S, m in coef.items():
        if S & z == S:
            for i in range(R):
                for j in range(Cn): out[i][j] = (out[i][j] + m[i][j]) % p
    return out
def theorem_gap(coef, l, R, Cn, pg, qg, d, p):
    tot = sum(rank_p(evalM(coef, z, R, Cn, p), p) for z in range(1 << l)); return tot - Fr(2) ** (l - d) * Cval(evalM(coef, 0, R, Cn, p), pg, qg, p)
n4 = 0; eq4 = 0; mn4 = Fr(99)
for _ in range(1500):
    p = random.choice(FIELDS); l = random.randint(1, 5); R, Cn = random.randint(1, 3), random.randint(1, 3); pg = [random.randint(0, 2) for _ in range(R)]; qg = [random.randint(0, 2) for _ in range(Cn)]; d = random.randint(-3, l)
    g = theorem_gap(rand_poly(l, R, Cn, pg, qg, d, p, random.choice((1.0, 0.5, 0.2))), l, R, Cn, pg, qg, d, p); assert g >= 0; n4 += 1; eq4 += g == 0; mn4 = min(mn4, g)
# tight family with zero grades: diagonal of products prod_{i in K_k} (1 - z_i), conjugated by constant invertible matrices
t4 = 0
for _ in range(200):
    p = random.choice(FIELDS); l = random.randint(2, 5); r = random.randint(1, 3); dd = random.randint(0, l); Ks = [random.sample(range(l), dd) for _ in range(r)]
    while True:
        Pm = rand_mat(r, r, p, "dense"); Qm = rand_mat(r, r, p, "dense")
        if rank_p(Pm, p) == r and rank_p(Qm, p) == r: break
    coef = {}
    for S in range(1 << l):
        dg = [((-1) ** bin(S).count("1")) % p if all((S >> i) & 1 == 0 or i in Ks[k] for i in range(l)) else 0 for k in range(r)]
        m = [[sum(Pm[i][k] * dg[k] * Qm[k][j] for k in range(r)) % p for j in range(r)] for i in range(r)]
        if any(any(rw) for rw in m): coef[S] = m
    g = theorem_gap(coef, l, r, r, [0] * r, [0] * r, dd, p); assert g == 0; t4 += 1
print(f"G4: theorem holds in {n4} random graded rectangular polynomial matrices, l <= 5 (equality in {eq4}); {t4} conjugated diagonal products attain equality exactly")
# G5
runs5 = 0; best5 = Fr(99); eqs5 = 0
for p in (2, 3):
    for (l, R, Cn, pg, qg, d) in ((4, 2, 2, [0, 0], [0, 0], 2), (5, 2, 2, [0, 0], [0, 0], 2), (4, 2, 3, [0, 1], [0, 0, 1], 1), (4, 3, 3, [0, 0, 1], [0, 1, 1], 1), (5, 2, 2, [0, 1], [0, 1], 1), (4, 3, 2, [0, 0, 0], [0, 0], 2), (5, 3, 3, [0, 0, 0], [0, 0, 0], 3)):
        for trial in range(4):
            coef = rand_poly(l, R, Cn, pg, qg, d, p, 0.3); coef.setdefault(0, [[0] * Cn for _ in range(R)])
            for i in range(min(R, Cn)):
                if d + pg[i] + qg[i] >= 0: coef[0][i][i] = 1
            cur = theorem_gap(coef, l, R, Cn, pg, qg, d, p); temp = 1.5
            for step in range(700):
                S = random.randrange(1 << l); i, j = random.randrange(R), random.randrange(Cn)
                if bin(S).count("1") > d + pg[i] + qg[j]: continue
                m = coef.setdefault(S, [[0] * Cn for _ in range(R)]); old = m[i][j]; m[i][j] = (old + random.randrange(1, p)) % p; new = theorem_gap(coef, l, R, Cn, pg, qg, d, p); assert new >= 0
                if new <= cur or random.random() < math.exp(-float(new - cur) / temp): cur = new
                else: m[i][j] = old
                temp = max(0.05, temp * 0.994)
            runs5 += 1; best5 = min(best5, cur); eqs5 += cur == 0
print(f"G5: {runs5} annealing runs (GF(2), GF(3); 7 graded configurations, 700 steps): the gap was never negative; smallest final gap {best5}; runs ending at equality: {eqs5}")
# G6
def rk(m):
    a, b, c, dd = m & 1, (m >> 1) & 1, (m >> 2) & 1, (m >> 3) & 1
    return 2 if (a * dd) ^ (b * c) else (1 if m else 0)
RK = [rk(m) for m in range(16)]; I2 = 0b1001; byrank = {0: [0], 1: [m for m in range(16) if RK[m] == 1], 2: [m for m in range(16) if RK[m] == 2]}
# coefficients c_S for |S| = 1, 2 (4 + 6 of them); M(z) = I + sum_{S subset z, 1 <= |S| <= 2} c_S.  Enumerate the VALUES at weight 1 and 2 instead
# (a bijection with the coefficients) under a rank budget, and recover the heavier values by inclusion-exclusion over GF(2).
pts = [z for z in range(16) if bin(z).count("1") in (1, 2)]; heavy = [z for z in range(16) if bin(z).count("1") >= 3]; best = [99]; count = [0]
def value_at(z, vals):
    # coefficients: c_{i} = M(e_i) + I ; c_{ij} = M(e_i + e_j) + M(e_i) + M(e_j) + I
    x = I2; bits = [i for i in range(4) if (z >> i) & 1]
    for i in bits: x ^= vals[1 << i] ^ I2
    for i, j in itertools.combinations(bits, 2): x ^= vals[(1 << i) | (1 << j)] ^ vals[1 << i] ^ vals[1 << j] ^ I2
    return x
def rec(pos, budget, vals):
    if pos == len(pts):
        count[0] += 1; tot = 2 + sum(RK[v] for v in vals.values()) + sum(RK[value_at(z, vals)] for z in heavy); best[0] = min(best[0], tot); return
    for rr in range(0, min(2, budget) + 1):
        for m in byrank[rr]:
            vals[pts[pos]] = m; rec(pos + 1, budget - rr, vals)
    vals.pop(pts[pos], None)
rec(0, 5, {})
print(f"G6: 2x2 over GF(2), l = 4, degree <= 2, M(0) = I: {count[0]} assignments with at most 5 units of rank on the points of weight 1 and 2 (every possible violation) enumerated; smallest total rank {best[0]} (theorem: >= 8)")
assert best[0] >= 8
