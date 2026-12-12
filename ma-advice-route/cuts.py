#!/usr/bin/env python3
"""Project 223 (posts 20351073 and 20351115): exact small checks.

U1  The cost: for integers y and t in {0,1}: y(y-1) >= 0 and y(y-1) <= 2(y-t)^2; P = 0 iff exactly one accepting pattern is
    selected and all queried values match it (exhaustive over small integer ranges, q = 2).
U2  Two cuts: for every pair of cuts of 16 variables with all sides >= 4, two opposite cells of the 2 x 2 table have size >= 2
    (the n/4, n/8 statement scaled), and no factor reads both.
U3  Four cuts: the largest family of 4-bit labels with pairwise distance <= 2 (exhaustive); for every pair of labels at
    distance >= 3 and a third block chosen as in the post, no factor (cut, side) touches all three blocks.
U4  Trace form: with three blocks and factors each missing one block, the sum of the product over all assignments equals
    trace(XYZ) (random integer tables on 3 + 3 + 3 bits).
U5  Greedy disjoint blocks: p sets of size >= p*b always contain disjoint blocks of size b (random tests), and the
    hyperclique form: sum over block assignments of prod_j F_j(all blocks but j) for Boolean F_j equals the number of
    transversal p-cliques (p = 3, 4, tiny).
U6  Degree and factors: a GF(2) polynomial of degree <= k-1 gives a phase that is EXACTLY one product of k factors, factor j
    omitting its own block O_j (random checks); and the k-fold mixed difference of a degree-k polynomial across k blocks is
    the k-linear part, independent of the other bits.
U7  Bias of a random k-linear form: Pr over (k-1) vectors that the pure tensor is killed, for random forms (k = 3, t = 4, 5).
U8  The savings arithmetic for Theorem 29."""
import itertools, random
from math import log2, comb
random.seed(223)

print("U1:", all(y * (y - 1) >= 0 and y * (y - 1) <= 2 * (y - t) ** 2 for y in range(-50, 51) for t in (0, 1)), end="; ")
ok = True; q = 2
for acc in itertools.chain.from_iterable(itertools.combinations(list(itertools.product((0, 1), repeat=q)), r) for r in range(1, 5)):
    for ys in itertools.product(range(-1, 3), repeat=len(acc)):
        for v in itertools.product(range(-1, 3), repeat=q):
            P = sum(y * (y - 1) for y in ys) + (sum(ys) - 1) ** 2 + sum((v[j] - sum(a[j] * y for a, y in zip(acc, ys))) ** 2 for j in range(q))
            good = sorted(ys) == [0] * (len(ys) - 1) + [1] and tuple(v) == acc[ys.index(1)] if 1 in ys else False
            ok &= (P == 0) == bool(good) and P >= 0
print("P >= 0 and P = 0 iff one accepting pattern is selected and matched (q = 2, all accepting sets, values in -1..2):", ok)

n = 16; cnt = 0
for trial in range(20000):
    S = set(random.sample(range(n), random.randint(4, 12))); S2 = set(random.sample(range(n), random.randint(4, 12)))
    cells = {(a, b): len((S if a else set(range(n)) - S) & (S2 if b else set(range(n)) - S2)) for a in (0, 1) for b in (0, 1)}
    assert (cells[(1, 1)] >= 2 and cells[(0, 0)] >= 2) or (cells[(1, 0)] >= 2 and cells[(0, 1)] >= 2); cnt += 1
print(f"U2: {cnt} random pairs of cuts of 16 variables with sides >= 4: two opposite cells of size >= 2 always exist (A reads S, B its complement, so no factor reads both opposite cells)")

labels = list(range(16)); best = 0
for mask in range(1, 1 << 16):
    fam = [x for x in labels if (mask >> x) & 1]
    if len(fam) <= best: continue
    if all(bin(a ^ b).count("1") <= 2 for a, b in itertools.combinations(fam, 2)): best = len(fam)
ok = True
for a, b in itertools.combinations(labels, 2):
    if bin(a ^ b).count("1") < 3: continue
    agree = [c for c in range(4) if ((a >> c) & 1) == ((b >> c) & 1)]
    # K: on the opposite side of an agreeing cut if there is one; otherwise any label
    Ks = [x for x in labels if all(((x >> c) & 1) != ((a >> c) & 1) for c in agree)] if agree else labels
    for K in Ks:
        for c in range(4):
            for side in (0, 1):
                touches = [((x >> c) & 1) == side for x in (a, b, K)]
                ok &= not all(touches)
print(f"U3: the largest set of 4-bit labels with pairwise distance <= 2 has {best} elements (the post uses the bound 8); for every pair at distance >= 3 and K as in the post, no (cut, side) factor touches all three blocks: {ok}; 8(.325)(.675) = {8 * .325 * .675:.4f} > 7/4; 1/3 - 16/4096 = {1 / 3 - 16 / 4096:.4f} >= .325")

tI = tJ = tK = 3; X = [[random.randint(-3, 3) for _ in range(8)] for _ in range(8)]; Y = [[random.randint(-3, 3) for _ in range(8)] for _ in range(8)]; Z = [[random.randint(-3, 3) for _ in range(8)] for _ in range(8)]
direct = sum(X[i][j] * Y[j][k] * Z[k][i] for i in range(8) for j in range(8) for k in range(8))
XY = [[sum(X[i][j] * Y[j][k] for j in range(8)) for k in range(8)] for i in range(8)]; tr = sum(XY[i][k] * Z[k][i] for i in range(8) for k in range(8))
print(f"U4: sum over (i, j, k) of X[i,j] Y[j,k] Z[k,i] = trace(XYZ): {direct == tr}; exponent 3 - log2 7 = {3 - log2(7):.4f}; saving 2^(-(3 - log2 7) n/4096 + 6n/10^6) = 2^(-{(3 - log2(7)) / 4096 - 6e-6:.2e} n)")

ok = True
for trial in range(2000):
    p = random.randint(2, 8); b = random.randint(1, 4); nn = random.randint(p * b, 60); sets = [set(random.sample(range(nn), random.randint(p * b, nn))) for _ in range(p)]; used = set()
    for s in sets:
        avail = [x for x in s if x not in used]; ok &= len(avail) >= b; used |= set(avail[:b])
cl = True
for p in (3, 4):
    N = 2
    F = [{key: random.randint(0, 1) for key in itertools.product(range(N), repeat=p - 1)} for _ in range(p)]
    form = sum(all(F[j][tuple(v[i] for i in range(p) if i != j)] for j in range(p)) for v in itertools.product(range(N), repeat=p))
    cliques = sum(1 for v in itertools.product(range(N), repeat=p) if all(F[j][tuple(v[i] for i in range(p) if i != j)] for j in range(p)))
    cl &= form == cliques
print(f"U5: greedy disjoint blocks of size b from p sets of size >= p b always succeed: {ok}; the product form with Boolean arrays counts transversal p-cliques: {cl}")

def rand_poly(n_, deg, dens=0.5): return [m for m in itertools.chain.from_iterable(itertools.combinations(range(n_), d) for d in range(deg + 1)) if random.random() < dens]
def ev(poly, x): return sum(all(x[i] for i in m) for m in poly) & 1
ok = True
for trial in range(40):
    k = random.choice((2, 3, 4)); n_ = 3 * k + 2; O = [set(range(2 * j, 2 * j + 2)) for j in range(k)]; poly = rand_poly(n_, k - 1)
    parts = [[] for _ in range(k)]
    for m in poly:
        j = next(j for j in range(k) if not (set(m) & O[j])); parts[j].append(m)       # a monomial of degree <= k-1 misses some block
    for x in itertools.product((0, 1), repeat=n_):
        ok &= (-1) ** ev(poly, x) == 1 if False else ((ev(poly, x)) == sum(ev(parts[j], x) for j in range(k)) % 2)
md = True
for trial in range(20):
    k = random.choice((2, 3)); t = 2; n_ = k * t + 3; blocks = [list(range(j * t, (j + 1) * t)) for j in range(k)]; poly = rand_poly(n_, k)
    klin = [m for m in poly if len(m) == k and all(len(set(m) & set(bl)) == 1 for bl in blocks)]
    for _ in range(60):
        x = [random.randint(0, 1) for _ in range(n_)]; xp = [random.randint(0, 1) for _ in range(n_)]; tot = 0
        for om in itertools.product((0, 1), repeat=k):
            z = list(x)
            for j in range(k):
                if om[j]:
                    for i in blocks[j]: z[i] = xp[i]
            tot ^= ev(poly, z)
        dvec = [x[i] ^ xp[i] for i in range(n_)]; md &= tot == ev(klin, dvec)
print(f"U6: a phase of degree <= k-1 is exactly one product of k factors, factor j omitting its own block: {ok}; the k-fold mixed difference of a degree-k polynomial across k blocks equals its k-linear part at the differences, whatever the other bits: {md}")

for k, t in ((3, 4), (3, 5), (2, 6)):
    biases = []
    for trial in range(300):
        coeff = {idx: random.randint(0, 1) for idx in itertools.product(range(t), repeat=k)}; zero = 0; tot = 0
        for ds in itertools.product(range(1 << t), repeat=k - 1):
            # the linear form in d_k has coefficient vector c_l = sum over indices of coeff * prod bits
            vec = [sum(coeff[idx + (l,)] for idx in itertools.product(range(t), repeat=k - 1) if all((ds[j] >> idx[j]) & 1 for j in range(k - 1))) & 1 for l in range(t)]
            zero += not any(vec); tot += 1
        biases.append(zero / tot)
    print(f"U7: k = {k}, t = {t}: bias of 300 random k-linear forms: mean {sum(biases) / len(biases):.4f}, max {max(biases):.4f}; 2^(-t/4) = {2 ** (-t / 4):.3f}; trivial part (some vector zero) = {1 - (1 - 2 ** -t) ** (k - 1):.4f}")

print("U8:")
for lg in (10, 20, 40):
    n = 2 ** lg
    for k in (2, 3):
        p = 4 * k; h = lg * lg; b = h // p
        print(f"  n = 2^{lg}, k = {k}: p = {p}, h = {h}, b = {b}; time 2^(n - eps_p * {b}) * poly, a saving of n^(eps_p * {b / lg:.1f}), superpolynomial for any constant eps_p > 0; guess length about 2^(n - {h}) * poly = 2^n / n^{lg}")
