#!/usr/bin/env python3
"""Side project 248, items (1)-(6): exact checks of pjscruggs 20354591
(uniform upper-triangular 3x3, adaptive covers).  Self-contained; exact integer/rational
arithmetic for every inequality; 2^x bounds are rigorous rational intervals."""
import itertools
import math
from fractions import Fraction as Fr

FAIL = []


def check(cond, msg):
    print(("PASS " if cond else "FAIL ") + msg)
    if not cond:
        FAIL.append(msg)


# ---------- rigorous 2^x for rational x (rational intervals, outward rounding) ----------
P = 400


def rdn(x):
    return Fr((x.numerator << P) // x.denominator, 1 << P)


def rup(x):
    return Fr(-((-x.numerator << P) // x.denominator), 1 << P)


def ln2_iv():
    K = 200
    s = sum(Fr(1, (2 * k + 1) * 3 ** (2 * k + 1)) for k in range(K))
    tail = Fr(1, (2 * K + 1) * 3 ** (2 * K + 1)) * Fr(9, 8)
    return 2 * s, 2 * (s + tail)


LN2 = ln2_iv()


def exp_iv(y):
    """[lo, hi] containing exp(y), y a Fraction."""
    k = 0
    while abs(y) / (1 << k) > Fr(1, 2):
        k += 1
    z = y / (1 << k)
    N = 60
    s, t = Fr(0), Fr(1)
    for n in range(N):
        s += t
        t = t * z / (n + 1)
    R = 2 * abs(z) ** N / math.factorial(N)
    lo, hi = rdn(s - R), rup(s + R)
    assert lo > 0
    for _ in range(k):
        lo, hi = rdn(lo * lo), rup(hi * hi)
    return lo, hi


def pow2_iv(x):
    x = Fr(x)
    if x >= 0:
        return exp_iv(x * LN2[0])[0], exp_iv(x * LN2[1])[1]
    return exp_iv(x * LN2[1])[0], exp_iv(x * LN2[0])[1]


# ---------- the 64 matrices ----------
def mat(x):
    a, b, c, d, e, f = [(x >> i) & 1 for i in range(6)]
    return [[a, b, c], [0, d, e], [0, 0, f]]


def code(M):
    assert M[1][0] == 0 and M[2][0] == 0 and M[2][1] == 0, "left upper-triangular set"
    return M[0][0] | M[0][1] << 1 | M[0][2] << 2 | M[1][1] << 3 | M[1][2] << 4 | M[2][2] << 5


def rank2(M):
    rows = [int("".join(map(str, r)), 2) for r in M]
    r = 0
    for bit in reversed(range(len(M[0]))):
        piv = next((i for i in range(r, len(rows)) if rows[i] >> bit & 1), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i] >> bit & 1:
                rows[i] ^= rows[r]
        r += 1
    return r


X = range(64)
R = [rank2(mat(x)) for x in X]
bit = lambda x, i: (x >> i) & 1
a_, b_, c_, d_, e_, f_ = [lambda x, i=i: bit(x, i) for i in range(6)]

Nset = {x for x in X if x != 0}
Aset = {x for x in X if a_(x) and d_(x) and f_(x)}
Bset = set(X) - {0, 1, 3, 4, 5, 7, 8, 10, 24, 30, 32, 36, 48, 52}
Cset = {x for x in X if x >= 8 and (a_(x) or b_(x) or d_(x))}
Dset = set(X) - {0, 8, 16, 24, 30}
print("rank histogram", {r: R.count(r) for r in range(4)}, "mu =", Fr(sum(R), 64))
check(Fr(sum(R), 64) == Fr(117, 64), "mu = 117/64")
check([len(S) for S in (Nset, Aset, Bset, Cset, Dset)] == [63, 8, 50, 50, 59], "supports 63,8,50,50,59")
check(Aset == {x for x in X if R[x] == 3}, "A = full rank = [adf]")


def anf(tt):
    t = list(tt)
    for i in range(6):
        for x in range(64):
            if x >> i & 1:
                t[x] ^= t[x ^ (1 << i)]
    return max((bin(x).count("1") for x in range(64) if t[x]), default=-1)


ind = lambda S: [1 if x in S else 0 for x in X]
degs = {k: anf(ind(S)) for k, S in [("N", Nset), ("A", Aset), ("B", Bset), ("C", Cset), ("D", Dset)]}
print("ANF degrees of the indicators", degs)
check(degs["N"] == 6 and degs["B"] == 4 and degs["A"] == 3, "ANF deg N = 6, B = 4, A = 3")


def is_subspace(S):
    return 0 in S and all((u ^ v) in S for u in S for v in S)


def codim(S):
    return 6 - int(math.log2(len(S)))


C1 = {x for x in X if x < 8}                       # d = e = f = 0
C2 = {x for x in X if not (a_(x) or b_(x) or d_(x))}
D1 = {0, 8, 16, 24}                                 # span(8, 16)
D2 = {0, 30}                                        # span(30)
check(set(X) - Cset == C1 | C2 and is_subspace(C1) and is_subspace(C2) and (codim(C1), codim(C2)) == (3, 3),
      "complement of C = union of linear flats of codim 3,3")
check(set(X) - Dset == D1 | D2 and is_subspace(D1) and is_subspace(D2) and (codim(D1), codim(D2)) == (4, 5),
      "complement of D = span(8,16) u span(30), codim 4,5")
check([anf(ind(S)) for S in (C1, C2, D1, D2)] == [3, 3, 4, 5], "flat indicator degrees = codims (3,3,4,5)")
for nm, F1, F2 in [("C", C1, C2), ("D", D1, D2)]:
    p1, p2, q = Fr(64 - len(F1), 64), Fr(64 - len(F2), 64), Fr(64 - len(F1 | F2), 64)
    check(q >= p1 * p2, f"{nm}: q = {q} >= p1 p2 = {p1 * p2} (p1 = {p1}, p2 = {p2})")
# exact joint-hash mean for small n: E = sum_x prod_l (1 if v_l = 0 else 2^-r_l) <= q^n + e1 p2^n + e2 p1^n + e1 e2
for nm, F1, F2 in [("C", C1, C2), ("D", D1, D2)]:
    p1, p2, q = Fr(64 - len(F1), 64), Fr(64 - len(F2), 64), Fr(64 - len(F1 | F2), 64)
    ok = True
    for n in (1, 2, 3):
        for r1, r2 in itertools.product(range(4), repeat=2):
            e1, e2 = Fr(1, 2 ** r1), Fr(1, 2 ** r2)
            # per copy class: (in F1, in F2)
            w = {(i, j): 0 for i in (0, 1) for j in (0, 1)}
            for x in X:
                w[(int(x in F1), int(x in F2))] += 1
            E = Fr(0)
            for combo in itertools.product(list(w), repeat=n):
                mult = 1
                for cpt in combo:
                    mult *= w[cpt]
                v1 = any(cpt[0] for cpt in combo)
                v2 = any(cpt[1] for cpt in combo)
                E += mult * (e1 if v1 else 1) * (e2 if v2 else 1)
            E /= 64 ** n
            ok &= E <= q ** n + e1 * p2 ** n + e2 * p1 ** n + e1 * e2
    check(ok, f"{nm}: exact joint-hash mean <= q^n + e1 p2^n + e2 p1^n + e1 e2 (n<=3, r1,r2<=3)")


# ---------- prices: exact integer comparisons ----------
def log2_prod_lt(pairs, c):
    """sum_k h_k log2(num_k/den_k) < c (c Fraction) <=> prod (num/den)^(h c.den) < 2^(c.num)"""
    L = c.denominator
    num = den = 1
    for h, a, b in pairs:
        num *= a ** (h * L)
        den *= b ** (h * L)
    return num < den * 2 ** c.numerator


def log2_prod_gt(pairs, c):
    L = c.denominator
    num = den = 1
    for h, a, b in pairs:
        num *= a ** (h * L)
        den *= b ** (h * L)
    return num > den * 2 ** c.numerator


prices = {"N": Fr(137, 1000), "A": Fr(3), "B": Fr(1425, 1000), "C": Fr(1069, 1000), "D": Fr(494, 1000)}
lemma = {"N": [(6, 64, 63)], "B": [(4, 64, 50)], "C": [(3, 64, 50)], "D": [(4, 64, 60), (5, 60, 59)]}
for k, pr in lemma.items():
    v = sum(h * math.log2(a / b) for h, a, b in pr)
    check(log2_prod_lt(pr, prices[k]) and log2_prod_gt(pr, prices[k] - Fr(1, 1000)),
          f"price {k}: {v:.6f} in ({float(prices[k]) - .001:.3f}, {float(prices[k]):.3f})")

# ---------- rule 1: group orbits ----------
def rowop(i, j):  # row i += row j, i < j
    def g(x):
        M = mat(x)
        M[i] = [M[i][k] ^ M[j][k] for k in range(3)]
        return code(M)
    return g


def colop(i, j):  # col j += col i, i < j
    def g(x):
        M = mat(x)
        for r in range(3):
            M[r][j] ^= M[r][i]
        return code(M)
    return g


def refl(x):
    M = mat(x)
    return code([[M[2 - j][2 - i] for j in range(3)] for i in range(3)])


gens = [rowop(i, j) for i in range(3) for j in range(i + 1, 3)] + \
       [colop(i, j) for i in range(3) for j in range(i + 1, 3)] + [refl]
perms = [tuple(g(x) for x in X) for g in gens]
check(all(sorted(p) == list(X) for p in perms), "generators are bijections of the 64 upper-triangular codes")
check(all(p[x ^ y] == p[x] ^ p[y] for p in perms for x in X for y in X), "generators are GF(2)-linear")
check(all(R[p[x]] == R[x] for p in perms for x in X), "generators preserve rank")
# group closure
G = {tuple(X)}
frontier = [tuple(X)]
while frontier:
    nf = []
    for g in frontier:
        for p in perms:
            h = tuple(p[g[x]] for x in X)
            if h not in G:
                G.add(h)
                nf.append(h)
    frontier = nf
print("group order (as permutations of the 64 codes):", len(G))
orbits = {}
for x in X:
    orbits.setdefault(frozenset(g[x] for g in G), None)
orbits = sorted(orbits, key=min)
reps = [min(o) for o in orbits]
print("orbits (min rep: size, rank):", [(min(o), len(o), R[min(o)]) for o in orbits])
check(reps[1:] == [1, 2, 4, 8, 9, 12, 17, 18, 33, 41] and [R[r] for r in reps[1:]] == [1, 1, 1, 1, 2, 2, 2, 2, 2, 3],
      "ten nonzero orbit reps 1,2,4,8,9,12,17,18,33,41 with ranks 1,1,1,1,2,2,2,2,2,3")
T1 = lambda x: 4 * (x in Aset) + (x in Bset) + 3 * (x in Cset) + 4 * (x in Dset)
check(all(sum(T1(y) for y in o) == 4 * len(o) * R[min(o)] for o in orbits),
      "rule 1: orbit sums of 4A+B+3C+4D = 4|O| rank on every orbit")
avg = [Fr(sum(T1(g[x]) for g in G), 4 * len(G)) for x in X]
check(avg == [Fr(r) for r in R], "rule 1: group average of A+B/4+3C/4+D equals R at all 64 points")
for o in orbits:
    print("  orbit", min(o), "size", len(o), "sum 4A+B+3C+4D =", sum(T1(y) for y in o), "rank", R[min(o)])
# rule 2
check(all((x in Nset) + (x in Aset) + (x in Cset) >= R[x] for x in X), "rule 2: N + A + C >= R pointwise")
check({x for x in X if R[x] >= 2} <= Cset, "C contains every matrix of rank >= 2")

# ---------- masses and the lambda sums ----------
mu = Fr(117, 64)
rules = {
    1: [("A", 1, 8), ("B", Fr(1, 4), 50), ("C", Fr(3, 4), 50), ("D", 1, 59)],
    2: [("N", 1, 63), ("A", 1, 8), ("C", 1, 50)],
    3: [("one", 3, 64)],
}
prices["one"] = Fr(0)
masses = {k: [(t, w * Fr(sz, 64) / mu) for t, w, sz in v] for k, v in rules.items()}
tot = {k: sum(m for _, m in v) for k, v in masses.items()}
check(tot == {1: 1, 2: Fr(121, 117), 3: Fr(192, 117)}, f"mass sums {tot}")
claims = {1: (Fr(999, 1000), Fr(1048, 1000)), 2: (Fr(994, 1000), Fr(981, 1000)), 3: (Fr(1381, 1000), Fr(977, 1000))}
shift = Fr(999, 1000)
S = {}
for k, v in masses.items():
    for li, lam in enumerate((Fr(1, 4), Fr(3, 4))):
        lo = sum(m * pow2_iv(lam * (prices[t] - shift))[0] for t, m in v)
        hi = sum(m * pow2_iv(lam * (prices[t] - shift))[1] for t, m in v)
        S[(k, lam)] = (lo, hi)
        # the post's method: each power rounded up to a millionth, verified by a 4000th power
        up = Fr(0)
        for t, m in v:
            e = lam * (prices[t] - shift) * 4000
            assert e.denominator == 1
            e = int(e)
            U = math.ceil(1e6 * 2 ** (float(e) / 4000)) - 2
            while not (U ** 4000 * (2 ** -e if e < 0 else 1) >= 10 ** 24000 * (2 ** e if e > 0 else 1)):
                U += 1
            up += m * Fr(U, 10 ** 6)
        check(hi < claims[k][li] and up < claims[k][li],
              f"rule {k}, lambda = {lam}: sum in [{float(lo):.7f}, {float(hi):.7f}], post-style bound {float(up):.7f} < {float(claims[k][li])}")

# ---------- potential F(s) = 1 + 1000 t + 10 t^3, t = 2^(s/4) ----------
# sum_i m_i F(s + D_i) - F(s) = (M - 1) + 1000 (S1 - 1) t + 10 (S3 - 1) t^3 =: g(t)
def gmax(k, tlo, thi):
    """rigorous upper bound of g on [tlo, thi] using S upper bounds (sign-aware)."""
    M = tot[k]
    A1 = 1000 * (S[(k, Fr(1, 4))][1] - 1)
    A3 = 10 * (S[(k, Fr(3, 4))][1] - 1)
    # g is a sum of monotone terms; bound each at its worst endpoint
    t1 = thi if A1 > 0 else tlo
    t3 = thi if A3 > 0 else tlo
    return (M - 1) + A1 * t1 + A3 * t3 ** 3, A1, A3


# rule 1, s <= 0: t in (0, 1]; g(t) = t (A1 + A3 t^2) with A1 < 0 < A3: need A1 + A3 <= 0
_, A1, A3 = gmax(1, Fr(0), Fr(1))
check(tot[1] == 1 and A1 + A3 < 0, f"rule 1 range s<=0: g(t) = t(A1 + A3 t^2), A1 + A3 = {float(A1 + A3):.4f} < 0")
# post's numbers
check(1000 * (Fr(999, 1000) - 1) + 10 * (Fr(1048, 1000) - 1) < 0, "rule 1 with the post's pair: -1 + .48 < 0")
# rule 2, 0 < s < 30: t in (1, 2^7.5)
g2, A1, A3 = gmax(2, Fr(1), Fr(182))
check(A1 < 0 and A3 < 0 and g2 < 0, f"rule 2 range 0<s<30: both coefficients negative, g(1) <= {float(g2):.4f} < 0")
check(Fr(4, 117) + 1000 * (Fr(994, 1000) - 1) + 10 * (Fr(981, 1000) - 1) < 0, "rule 2 with the post's pair at t = 1")
# rule 3, s >= 30: t >= 2^7.5 > 181; g(t)/t <= (M-1) + A1 + A3 t^2 with t^2 >= 2^15
_, A1, A3 = gmax(3, Fr(181), Fr(181))
check(A3 < 0 and (tot[3] - 1) + A1 + A3 * 2 ** 15 < 0,
      f"rule 3 range s>=30: (M-1) + A1 + A3*2^15 = {float((tot[3] - 1) + A1 + A3 * 2 ** 15):.1f} < 0")
check((Fr(192, 117) - 1) + 381 + 10 * (Fr(977, 1000) - 1) * 2 ** 15 < 0, "rule 3 with the post's pair")
# where do the three rules actually work?  (float, for the boundary discussion)
def gf(k, s):
    M = float(tot[k])
    s1 = float(S[(k, Fr(1, 4))][1]); s3 = float(S[(k, Fr(3, 4))][1])
    t = 2 ** (s / 4)
    return (M - 1) + 1000 * (s1 - 1) * t + 10 * (s3 - 1) * t ** 3
for k in (1, 2, 3):
    ok = [s / 10 for s in range(-400, 600) if gf(k, s / 10) <= 0]
    print(f"  float: rule {k} satisfies the potential inequality for s in [{min(ok)}, {max(ok)}] (grid .1, window [-40,60))")

# ---------- degree control ----------
Dmax = max(prices[t] for k in (1, 2) for t, _ in masses[k]) - shift
check(Dmax == Fr(2001, 1000) and 30 + Dmax < 33, f"max increment {Dmax}: s < 30 + 2.001 < 33 throughout")

# ---------- the .426 fix (20354139 / 242 C) ----------
check(1000 ** 1000 < 2 ** 213 * 863 ** 1000, "1000^1000 < 2^213 863^1000, i.e. 2 log2(1000/863) < .426")
print("  2 log2(1000/863) =", 2 * math.log2(1000 / 863))

# ---------- how slow is 2^-Omega(b) ----------
for target in (2, 1.1, 1.01):
    # F(-.0005 b) - 1 = 1000 * 2^(-b/8000) + 10 * 2^(-3b/8000) <= target - 1
    b = 0
    while 1000 * 2 ** (-b / 8000) + 10 * 2 ** (-3 * b / 8000) > target - 1:
        b += 100
    print(f"  potential bound F(-.0005b) <= {target} first at b ~ {b}")

print("ALL PASS" if not FAIL else f"{len(FAIL)} FAILURES: {FAIL}")
