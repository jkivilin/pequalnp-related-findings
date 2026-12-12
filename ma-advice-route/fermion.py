#!/usr/bin/env python3
"""Project 183, part A (post 20345569): exact and numerical small checks.

G1  The list (x, y, xy, x^2 y, ...) over GF(16) truncated to R bits: largest bias over all nonzero
    linear forms against (number of y-blocks - 1)/2^(n/2) and R/2^(n/2); collision probability on
    every n-subset against (1 + 2^n max bias^2)/2^n.
G2  The pivot argument on random small instances (exact, rank modulo a prime): for a sparse vector
    nonzero on a list H, frozen sites, maximal-weight difference sets and the marked columns
    (creation/annihilation products with Jordan-Wigner signs), the retained columns are linearly
    independent, and every other retained column that hits a pivot row has a strictly heavier
    flip set.
G3  Wei et al. Lemma 13 numerically: rank of the degree-p Majorana matrix on the vacuum and on
    random Gaussian states of 4 and 5 modes equals sum_q C(n, p - 2q).
G4  The disconnected-site Walsh extension with explicit matrices, 5 sites and an appended site,
    B = {0, 2, 3}: X_i (Z...) X_j = -i gamma gamma; the projected characters are joint eigenvectors with
    the stated eigenvalue bits; a product of Majorana braids (a Gaussian unitary acting only on
    B and the appended site) maps each of them to a basis state, by an injective affine map of x;
    the projection is a sum of four Gaussian images."""
import itertools, random, sys
from fractions import Fraction as Fr
from math import comb
import numpy as np
sys.path.insert(0, ".")
from lemma_core import GF
random.seed(1830); np.random.seed(1830)
par = lambda x: bin(x).count("1") & 1

print("G1")
F = GF(4); m = 4; n = 8
def tape(x, y, R):
    blocks = [x, y]; cur = y
    while len(blocks) * m < R: cur = F.mul(cur, x); blocks.append(cur)
    v = 0
    for i, b in enumerate(blocks): v |= b << (m * i)
    return v & ((1 << R) - 1)
for R in (12, 16, 18, 20):
    H = [tape(x, y, R) for x in range(16) for y in range(16)]; assert len(set(H)) == 256
    f = [0] * (1 << R)
    for hh in H: f[hh] += 1
    h = 1
    while h < len(f):
        for i in range(0, len(f), 2 * h):
            for j in range(i, i + h):
                a, b = f[j], f[j + h]; f[j], f[j + h] = a + b, a - b
        h *= 2
    mb = max(abs(c) for c in f[1:]); nyb = -(-R // m) - 1                 # number of y-blocks (including a truncated one)
    assert mb <= (nyb - 1) * 16 or nyb <= 1
    line = f"  R = {R}: largest |bias| = {mb}/256 = {mb / 256:.4f}; root bound (y-blocks - 1)/16 = {(nyb - 1) / 16:.4f}; the post's R/16 = {R / 16:.2f}"
    if R == 16:
        worst = 0
        for S in itertools.combinations(range(R), n):
            mask = sum(1 << i for i in S); cntd = {}
            for hh in H: cntd[hh & mask] = cntd.get(hh & mask, 0) + 1
            worst = max(worst, sum(c * c for c in cntd.values()))
        bound = (1 + 256 * (mb / 256) ** 2) / 256
        assert worst / 65536 <= bound + 1e-12
        line += f"; collision on the worst of {comb(R, n)} n-sets = {worst / 65536:.5f} <= (1 + 2^n bias^2)/2^n = {bound:.5f} (1/2^n = {1 / 256:.5f})"
    print(line)

print("G2")
PR = (1 << 61) - 1
def rank_mod(cols):
    piv = {}; r = 0
    for col in cols:
        col = dict(col)
        while col:
            lead = min(col)
            if lead in piv:
                c = col[lead]; pc = piv[lead]; fct = c * pow(pc[lead], PR - 2, PR) % PR
                for k2, v2 in pc.items():
                    nv = (col.get(k2, 0) - fct * v2) % PR
                    if nv: col[k2] = nv
                    else: col.pop(k2, None)
            else: piv[lead] = col; r += 1; break
    return r
def apply_ops(x, S, sigma):
    """product over S (increasing site order, rightmost acts first is immaterial up to a global sign) of a_i (sigma_i = 1) or a_i^dagger (sigma_i = 0); returns (sign, new x) or None"""
    sign = 1
    for i in S:
        bit = (x >> i) & 1
        if bit != (sigma >> i) & 1: return None
        if par(x & ((1 << i) - 1)): sign = -sign
        x ^= 1 << i
    return sign, x
tot_cols = 0; inst = 0; hits = 0
for trial in range(40):
    R = random.choice((8, 9, 10)); n = random.choice((2, 3)); nH = 1 << n
    H = random.sample(range(1 << R), nH)
    extra = set()
    for hh in H:                                                 # near neighbours so that the difference sets E are nontrivial
        for _ in range(random.randint(0, 3)): extra.add(hh ^ sum(1 << i for i in random.sample(range(R), random.randint(1, 2))))
    extra |= set(random.sample(range(1 << R), 8)); supp = sorted(set(H) | extra)
    psi = {x: random.randint(1, 9) * random.choice((1, -1)) for x in supp}
    f = 2; Fz = None
    while Fz is None:
        for cand in itertools.combinations(range(R), f):
            fm = sum(1 << i for i in cand)
            if all(bin(x ^ hh).count("1") <= f for hh in H for x in supp if (x ^ hh) & fm == 0): Fz = fm; break
        if Fz is None: f += 1
    if R - 2 * f < n: continue
    marks = {}
    for hh in H:
        fiber = [x for x in supp if (x ^ hh) & Fz == 0]; xh = max(fiber, key=lambda x: x ^ hh); E = xh ^ hh      # w(E) = the integer E itself
        free = [i for i in range(R) if not ((E | Fz) >> i) & 1]
        for S in itertools.combinations(free, n):
            sm = sum(1 << i for i in S); key = (sm, hh & sm)
            if key not in marks: marks[key] = (xh ^ sm, E)
    cols = {}
    for (sm, sig), (row, E) in marks.items():
        S = [i for i in range(R) if (sm >> i) & 1]; col = {}
        for x, v in psi.items():
            res = apply_ops(x, S, sig)
            if res: col[res[1]] = (col.get(res[1], 0) + res[0] * v) % PR
        assert col.get(row, 0) != 0; cols[(sm, sig)] = col
    for (sm, sig), (row, E) in marks.items():
        for (tm, tau), col in cols.items():
            if (tm, tau) != (sm, sig) and col.get(row, 0): assert tm > sm; hits += 1
    order = sorted(cols, key=lambda k2: -k2[0])
    assert rank_mod([cols[k2] for k2 in order]) == len(cols); tot_cols += len(cols); inst += 1
print(f"  {inst} random instances (8 to 10 sites, n = 2, 3, sparse vectors with near neighbours of the list): {tot_cols} retained columns in all, linearly independent in every instance; "
      f"{hits} off-pivot hits, each from a strictly heavier flip set")

print("G3")
X = np.array([[0, 1], [1, 0]], dtype=complex); Y = np.array([[0, -1j], [1j, 0]]); Z = np.diag([1, -1]).astype(complex); I2 = np.eye(2, dtype=complex)
def kron(ops):
    out = np.array([[1]], dtype=complex)
    for o in ops: out = np.kron(out, o)
    return out
def majoranas(N):
    g = []
    for i in range(N):
        g.append(kron([Z] * i + [X] + [I2] * (N - i - 1))); g.append(kron([Z] * i + [Y] + [I2] * (N - i - 1)))
    return g
for N in (4, 5):
    g = majoranas(N)
    for a in range(2 * N):
        for b in range(2 * N): assert np.allclose(g[a] @ g[b] + g[b] @ g[a], 2 * np.eye(1 << N) * (a == b))
    for kind in ("vacuum", "random even Gaussian", "random odd Gaussian"):
        st = np.zeros(1 << N, dtype=complex); st[0] = 1
        if kind != "vacuum":
            for _ in range(12):
                a, b = random.sample(range(2 * N), 2); th = random.uniform(0, 6.28); st = np.cos(th) * st + np.sin(th) * (g[a] @ g[b] @ st)
            if "odd" in kind: st = g[random.randrange(2 * N)] @ st
        for p in range(N + 1):
            cols = []
            for J in itertools.combinations(range(2 * N), p):
                v = st.copy()
                for a in reversed(J): v = g[a] @ v
                cols.append(v)
            rk = np.linalg.matrix_rank(np.array(cols).T, tol=1e-8); assert rk == sum(comb(N, p - 2 * q) for q in range(p // 2 + 1))
    print(f"  {N} modes: rank of F_p equals sum_q C({N}, p - 2q) for every p <= {N} on the vacuum and on random even and odd Gaussian states")

print("G4")
sites = 5; anc = 5; N = 6; g = majoranas(N); B = [0, 2, 3]; chain = B + [anc]; dim = 1 << N
def site_op(op, i): return kron([I2] * i + [op] + [I2] * (N - i - 1))
def basis_index(bits): return sum(b << (N - 1 - i) for i, b in enumerate(bits))       # site 0 is the leftmost tensor factor
Had = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)
WB = kron([Had if i in B else I2 for i in range(N)])
Zstr = np.eye(dim, dtype=complex)
for i in chain: Zstr = Zstr @ site_op(Z, i)
Peven = (np.eye(dim) + Zstr) / 2
pairs = []
for r in range(len(chain) - 1):
    i, j = chain[r], chain[r + 1]; op = site_op(X, i)
    for l in range(i + 1, j): op = op @ site_op(Z, l)
    op = op @ site_op(X, j)
    assert np.allclose(op, -1j * g[2 * i + 1] @ g[2 * j]); pairs.append((2 * i + 1, 2 * j, op, i, j))
# the Gaussian unitary: braids moving each pair onto the standard pair of a site of B, the two endpoints onto the appended site
loc = {a: a for a in range(2 * N)}; V = np.eye(dim, dtype=complex)
def move(orig, target):
    global V
    cur = loc[orig]
    if cur == target: return
    Bm = (np.eye(dim) + g[cur] @ g[target]) / np.sqrt(2); V = Bm @ V
    other = next(o for o, c in loc.items() if c == target); loc[orig], loc[other] = target, cur
for (u, v, op, i, j) in pairs: move(u, 2 * i); move(v, 2 * i + 1)
move(2 * chain[0], 2 * anc); move(2 * anc + 1, 2 * anc + 1)
assert np.allclose(V @ V.conj().T, np.eye(dim))
for l in range(N):
    if l not in chain: assert np.allclose(V @ site_op(Z, l), site_op(Z, l) @ V)        # untouched sites stay untouched
images = {}
for x in range(1 << sites):
    xb = [(x >> (sites - 1 - i)) & 1 for i in range(sites)]
    e = np.zeros(dim, dtype=complex)
    for ab in (0, 1): e[basis_index(xb + [ab])] = 1
    s = Peven @ (WB @ e); assert np.linalg.norm(s) > 1e-9
    for (u, v, op, i, j) in pairs:
        gap = sum(xb[l] for l in range(i + 1, min(j, sites)))
        ev = (-1) ** (xb[i] + (xb[j] if j < sites else 0) + gap); assert np.allclose(op @ s, ev * s)
    t = V @ s; nz = [k2 for k2 in range(dim) if abs(t[k2]) > 1e-9]; assert len(nz) == 1; images[x] = nz[0]
    # four Gaussian images: the two ancilla basis states, with and without the Z string
    parts = []
    for ab in (0, 1):
        e1 = np.zeros(dim, dtype=complex); e1[basis_index(xb + [ab])] = 1; w = WB @ e1; parts += [w / 2, Zstr @ w / 2]
    assert np.allclose(sum(parts), s)
assert len(set(images.values())) == 1 << sites
def to_x(bits): return sum(b << (sites - 1 - i) for i, b in enumerate(bits))
base = images[0]
for x in range(1 << sites):
    for y in range(1 << sites): assert images[x ^ y] ^ base == (images[x] ^ base) ^ (images[y] ^ base)
print(f"  5 sites + 1 appended, B = {B}: the string operators are -i times disjoint Majorana pairs; all 32 projected characters are joint eigenvectors with eigenvalue bits x_i + x_j + gap bits;")
print(f"  a product of Majorana braids on B and the appended site (commuting with Z on the other sites) sends each to a single basis state; the map x -> basis state is injective and affine; the projection is a sum of 4 Gaussian images")
