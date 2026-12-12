#!/usr/bin/env python3
"""Project 184, part C (post 20345909): exact small checks with explicit random Cliffords.

L1  K = ker A intersected with the even masks is self-orthogonal (A = flip masks of the pulled-back
    Majoranas); sum over K of w^|u| <= (1 + w^2)^R for several w.
L2  L_0 computed directly; L_v <= L_0 for every v; L_0 z^(2t) <= (1 + 6 z^2 + z^4)^R for several z.
L3  ||Gamma||_F^2 / M <= 1 + (L_0 / M)(eps^2 + 2 p) with p = Pr[Delta in A(Ball_2t)] computed exactly.
L4  Short differences: for l = 1, 2, 3 the l-fold sum of differences has squared l2 norm
    <= 2^-R + eps^(4l), and p^l <= Pr[sum in A(Ball_2tl)] <= sqrt(|A(Ball_2tl)|) * norm.
L5  The arithmetic: 1 - 2 H2(0.07), 0.14 log2 3, and M / C at t = 0.14 n."""
import itertools, random
from math import log2, comb, sqrt
import numpy as np
random.seed(1841); np.random.seed(1841)
par = lambda x: bin(x).count("1") & 1
IRR = {3: 0b1011, 4: 0b10011}
def gmul(a, b, n):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> n: a ^= IRR[n]
    return r
X = np.array([[0, 1], [1, 0]], dtype=complex); Y = np.array([[0, -1j], [1j, 0]]); Z = np.diag([1, -1]).astype(complex); I2 = np.eye(2, dtype=complex)
Hd = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2); Sg = np.diag([1, 1j])
def kron(ops):
    out = np.array([[1]], dtype=complex)
    for o in ops: out = np.kron(out, o)
    return out
def one(op, i, R): return kron([I2] * i + [op] + [I2] * (R - i - 1))
def cnot(c, t, R):
    dim = 1 << R; P = np.zeros((dim, dim), dtype=complex)
    for x in range(dim):
        y = x ^ (1 << (R - 1 - t)) if (x >> (R - 1 - c)) & 1 else x; P[y, x] = 1
    return P
def fwht(a):
    a = np.array(a, dtype=float); h = 1
    while h < len(a):
        a = a.reshape(-1, 2, h); a = np.stack((a[:, 0, :] + a[:, 1, :], a[:, 0, :] - a[:, 1, :]), axis=1).reshape(-1); h *= 2
    return a
def run(n, t, kind):
    R = 2 * n; N = 1 << n; dim = 1 << R
    H = [x | (gmul(x, gmul(x, x, n), n) << n) for x in range(N)]
    psi = np.zeros(dim, dtype=complex)
    for hh in H: psi[hh] = np.exp(2j * np.pi * random.random()) / np.sqrt(N)
    U = np.eye(dim, dtype=complex)
    if kind == "random":
        for _ in range(40 * R):
            k = random.randrange(3)
            if k == 0: U = one(Hd, random.randrange(R), R) @ U
            elif k == 1: U = one(Sg, random.randrange(R), R) @ U
            else:
                c, tt = random.sample(range(R), 2); U = cnot(c, tt, R) @ U
    elif kind == "all Hadamard": U = kron([Hd] * R)
    gam = []
    for i in range(R): gam.append(kron([Z] * i + [X] + [I2] * (R - i - 1))); gam.append(kron([Z] * i + [Y] + [I2] * (R - i - 1)))
    flips = [int(np.argmax(np.abs((U.conj().T @ g @ U)[:, 0]))) for g in gam]
    def Aof(mask):
        v = 0; a = 0
        while mask:
            if mask & 1: v ^= flips[a]
            mask >>= 1; a += 1
        return v
    Amap = [Aof(mk) for mk in range(1 << (2 * R))] if R <= 6 else None
    A = (lambda mk: Amap[mk]) if Amap else Aof
    # L1
    K = [mk for mk in range(1 << (2 * R)) if par(mk) == 0 and A(mk) == 0] if R <= 6 else None
    if K is None:                                                # R = 8: enumerate the kernel through a basis
        basis = []; ker = []
        for a in range(2 * R):
            cur = flips[a]; tag = 1 << a
            for bv, bt in basis:
                if cur ^ bv < cur: cur ^= bv; tag ^= bt
            if cur: basis.append((cur, tag)); basis.sort(reverse=True)
            else: ker.append(tag)
        allk = [0]
        for kb in ker: allk += [x ^ kb for x in allk]
        K = [u for u in allk if par(u) == 0]
    assert len(K) in (1 << R, 1 << (R - 1))
    Ks = random.sample(K, min(len(K), 60))
    for u in Ks:
        for u2 in Ks: assert par(u & u2) == 0
    for w in (0.2, 0.5, 1.0, 2.0): assert sum(w ** bin(u).count("1") for u in K) <= (1 + w * w) ** R * (1 + 1e-12)
    # L2
    masks = [sum(1 << a for a in J) for J in itertools.combinations(range(2 * R), t)]; M = len(masks)
    mu = {}
    for mk in masks: mu[A(mk)] = mu.get(A(mk), 0) + 1
    L0 = sum(c * c for c in mu.values())
    Lv = {}
    for c1, m1 in mu.items():
        for c2, m2 in mu.items(): Lv[c1 ^ c2] = Lv.get(c1 ^ c2, 0) + m1 * m2
    assert max(Lv.values()) == Lv[0] == L0
    best = min((1 + 6 * z * z + z ** 4) ** R / z ** (2 * t) for z in (0.1, 0.2, 0.3, 0.4, 0.5, 0.7)); assert L0 <= best * (1 + 1e-12)
    # L3
    cnt = np.zeros(dim)
    for hh in H: cnt[hh] += 1
    bias = fwht(cnt) / N; eps = float(np.abs(bias[1:]).max())
    dd = np.zeros(dim)
    for x in H:
        for y in H: dd[x ^ y] += 1.0 / (N * N)
    ball = lambda rad: {A(sum(1 << a for a in J)) for i in range(rad + 1) for J in itertools.combinations(range(2 * R), i)}
    img = ball(2 * t); p = float(sum(dd[v] for v in img if v))
    Upsi = U @ psi; cols = []
    for J in itertools.combinations(range(2 * R), t):
        v = Upsi
        for a in reversed(J): v = gam[a] @ v
        cols.append(v)
    Fm = np.array(cols).T; G = Fm.conj().T @ Fm; fro = float((np.abs(G) ** 2).sum()) / M
    assert fro <= 1 + (L0 / M) * (eps * eps + 2 * p) + 1e-9
    # L4
    hatd = bias ** 2; out = []
    for l in (1, 2, 3):
        norm2 = float((hatd ** (2 * l)).sum()) / dim; assert norm2 <= 2.0 ** (-R) + eps ** (4 * l) + 1e-12
        dist = fwht(hatd ** l) / dim; rad = min(2 * t * l, 2 * R)
        S = ball(rad) if rad <= 6 else set(range(dim)); pr = float(sum(dist[v] for v in S))
        pin = float(sum(dd[v] for v in img)); assert pin ** l <= pr + 1e-9 <= sqrt(len(S)) * sqrt(norm2) + 1e-9; out.append((l, pr))
    return M, L0, eps, p, fro
for (n, t) in ((3, 2), (3, 3), (4, 2), (4, 3)):
    for kind in ("identity", "all Hadamard", "random", "random"):
        M, L0, eps, p, fro = run(n, t, kind)
        print(f"  {2 * n} qubits, t = {t}, Clifford {kind}: M = {M}, L_0 = {L0} (L_0/M = {L0 / M:.2f}, 3^t = {3 ** t}); eps = {eps:.3f}, p = {p:.3f}; ||Gamma||_F^2/M = {fro:.3f} <= 1 + (L_0/M)(eps^2 + 2p) = {1 + (L0 / M) * (eps * eps + 2 * p):.2f}")
print("  in all 16 runs: K self-orthogonal; enumerator bound; L_v <= L_0; pair-enumerator bound; the l-fold sum bounds for l = 1, 2, 3")
H2 = lambda x: -x * log2(x) - (1 - x) * log2(1 - x)
print(f"L5  1 - 2 H2(0.07) = {1 - 2 * H2(0.07):.5f}; 0.14 log2 3 = {0.14 * log2(3):.5f}; largest c with c log2 3 < 1 - 2 H2(c/2): about {max(c / 1000 for c in range(1, 300) if c / 1000 * log2(3) < 1 - 2 * H2(c / 2000)):.3f}")
for (n, a) in ((1000, 3), (10 ** 6, 3)):
    R = n ** a; t = int(0.14 * n)
    lr = sum(log2((2 * R - i) / (R - i)) for i in range(0, t, max(1, t // 2000))) * max(1, t // 2000)
    print(f"    n = {n}, a = {a}: log2(C(2R,t)/C(R,t)) = {lr / n:.5f} n (t = 0.14 n)")
