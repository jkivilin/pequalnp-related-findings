#!/usr/bin/env python3
"""Project 184, part B (posts 20345828 and 20345858): exact and numerical small checks.

K1  The list (x, x^3) and (x, x^3, x^5) over GF(2^n), n = 5..9: largest parity bias against
    (deg - 1)/sqrt(N) and against eps = 2 ceil(R/n)/sqrt(N); every nonzero difference has at most 2
    ordered representations.
K2  Gram row sums for explicit random Cliffords on 6 and 8 qubits (list (x, x^3) over GF(8), GF(16),
    random phases), degree-p Majorana columns, p = 2, 3:
    - the pulled-back generators are Paulis whose flip masks span the whole space;
    - every off-diagonal Gram entry is bounded by eps (zero flip) or r(v)/N (flip v);
    - within a part (fixed subset of redundant generators) the flip masks are distinct;
    - row sum of squares <= 1 + (zero-flip terms) eps^2 + sum of (r(v)/N)^2 <= 1 + B (eps^2 + 2 p_ball),
      with p_ball the exact largest probability that a difference lies in a radius-p ball in the
      chosen flip basis;
    - rank of the column matrix >= M / (largest row sum), and the projection inequality for a
      perturbed vector.
K3  The numbers of version 2 and the exponents of version 1."""
import itertools, random
from math import log2, comb, ceil, sqrt, e
import numpy as np
random.seed(1840); np.random.seed(1840)
par = lambda x: bin(x).count("1") & 1
IRR = {3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011, 8: 0b100011011, 9: 0b1000010001}
def gmul(a, b, n):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> n: a ^= IRR[n]
    return r
def the_list(n, blocks):
    out = []
    for x in range(1 << n):
        v = 0; cur = x; x2 = gmul(x, x, n)
        for k in range(blocks): v |= cur << (n * k); cur = gmul(cur, x2, n)
        out.append(v)
    return out
def fwht(a):
    a = a.copy(); h = 1
    while h < len(a):
        a = a.reshape(-1, 2, h); a = np.stack((a[:, 0, :] + a[:, 1, :], a[:, 0, :] - a[:, 1, :]), axis=1).reshape(-1); h *= 2
    return a

print("K1")
for n in range(5, 10):
    for blocks in (2, 3):
        R = n * blocks
        if R > 22: continue
        H = the_list(n, blocks); N = 1 << n; assert len(set(H)) == N
        cnt = np.zeros(1 << R, dtype=np.int64)
        for hh in H: cnt[hh] += 1
        mb = int(np.abs(fwht(cnt))[1:].max()); deg = 2 * blocks - 1
        assert mb <= (deg - 1) * sqrt(N) + 1e-9 and mb <= 2 * ceil(R / n) * sqrt(N)
        rep = {}
        for x in H:
            for y in H:
                if x != y: rep[x ^ y] = rep.get(x ^ y, 0) + 1
        assert max(rep.values()) <= 2
        print(f"  n = {n}, R = {R}: largest |sum| = {mb} <= (deg-1) sqrt(N) = {(deg - 1) * sqrt(N):.1f} (eps sqrt(N) N = {2 * blocks * sqrt(N):.1f}); every nonzero difference has at most {max(rep.values())} ordered representations")

print("K2")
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
def random_clifford(R, ngates):
    U = np.eye(1 << R, dtype=complex)
    for _ in range(ngates):
        k = random.randrange(3)
        if k == 0: U = one(Hd, random.randrange(R), R) @ U
        elif k == 1: U = one(Sg, random.randrange(R), R) @ U
        else:
            c, t = random.sample(range(R), 2); U = cnot(c, t, R) @ U
    return U
def reduce_basis(vs):
    basis = []
    for v in vs:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v)
    return basis
def run(n, p, kind, rows_to_check):
    R = 2 * n; N = 1 << n; dim = 1 << R; H = the_list(n, 2)
    psi = np.zeros(dim, dtype=complex)
    for hh in H: psi[hh] = np.exp(2j * np.pi * random.random()) / np.sqrt(N)
    U = {"identity": np.eye(dim, dtype=complex), "all Hadamard": kron([Hd] * R)}.get(kind)
    if U is None: U = random_clifford(R, 40 * R)
    gam = []
    for i in range(R): gam.append(kron([Z] * i + [X] + [I2] * (R - i - 1))); gam.append(kron([Z] * i + [Y] + [I2] * (R - i - 1)))
    flips = []
    for g in gam:
        Pm = U.conj().T @ g @ U; col = Pm[:, 0]; v = int(np.argmax(np.abs(col)))
        assert abs(abs(col[v]) - 1) < 1e-9 and np.sum(np.abs(Pm) > 1e-9) == dim          # a Pauli: one unit entry per column
        flips.append(v)
    assert len(reduce_basis(flips)) == R
    # exact list data
    cnt = np.zeros(dim, dtype=np.int64)
    for hh in H: cnt[hh] += 1
    eps = float(np.abs(fwht(cnt))[1:].max()) / N
    rep = {}
    for x in H:
        for y in H:
            if x != y: rep[x ^ y] = rep.get(x ^ y, 0) + 1
    # a flip basis among the generators
    I = []; basis = []
    for a, f in enumerate(flips):
        cur = f
        for b in basis: cur = min(cur, cur ^ b)
        if cur: basis.append(cur); I.append(a)
    red = [a for a in range(2 * R) if a not in I]; assert len(I) == R
    # coordinates in the flip basis, and the exact largest ball probability
    coord = {}
    for mask in range(1 << R):
        v = 0
        for k2 in range(R):
            if (mask >> k2) & 1: v ^= flips[I[k2]]
        coord[v] = mask
    ballp = 0.0; dvals = [(coord[v], c) for v, c in rep.items()] + [(0, N)]
    for centre in range(1 << R):
        tot = sum(c for y, c in dvals if bin(y ^ centre).count("1") <= p); ballp = max(ballp, tot / (N * N))
    B = sum(comb(R, i) for i in range(p + 1)); Mcols = list(itertools.combinations(range(2 * R), p)); M = len(Mcols)
    Upsi = U @ psi; cols = []
    for J in Mcols:
        v = Upsi
        for a in reversed(J): v = gam[a] @ v
        cols.append(v)
    Fm = np.array(cols).T; G = Fm.conj().T @ Fm; A2 = np.abs(G) ** 2; rowsums = A2.sum(axis=1)
    sets = [frozenset(J) for J in Mcols]; worst_struct = 0.0; maxzero = 0
    for si in rows_to_check(M):
        S = sets[si]; zero = 0; struct = 1.0; parts = {}
        for ti, Tset in enumerate(sets):
            if ti == si: continue
            v = 0
            for a in S ^ Tset: v ^= flips[a]
            parts.setdefault(frozenset(Tset & set(red)), []).append(v)
            if v == 0: assert abs(G[si, ti]) <= eps + 1e-9; zero += 1; struct += eps * eps
            else: rr = rep.get(v, 0) / N; assert abs(G[si, ti]) <= rr + 1e-9; struct += rr * rr
        for rho, vs in parts.items(): assert len(vs) == len(set(vs)) and len(rho) <= p
        assert len(parts) <= B and zero <= B
        assert rowsums[si] <= struct + 1e-9 <= 1 + B * (eps * eps + 2 * ballp) + 1e-9
        worst_struct = max(worst_struct, struct); maxzero = max(maxzero, zero)
    rk = np.linalg.matrix_rank(Fm, tol=1e-8); assert rk >= M / rowsums.max() - 1e-9
    # projection inequality for a perturbed vector
    delta = 0.3; noise = np.random.randn(dim) + 1j * np.random.randn(dim); noise *= delta / np.linalg.norm(noise); phi = Upsi + noise
    keep = random.sample(range(M), min(M, 40))                      # a low-rank competitor: the span of 40 columns of F(phi)
    cols2 = []
    for J in [Mcols[i] for i in keep]:
        v = phi
        for a in reversed(J): v = gam[a] @ v
        cols2.append(v)
    Qm, _ = np.linalg.qr(np.array(cols2).T); cap = np.linalg.norm(Qm.conj().T @ Fm) ** 2
    assert cap <= sqrt(Qm.shape[1]) * sqrt(A2.sum()) + 1e-6
    return M, B, eps, ballp, float(rowsums.max()), worst_struct, maxzero, rk
for (n, p) in ((3, 2), (3, 3), (4, 2), (4, 3)):
    for kind in ("identity", "all Hadamard", "random", "random"):
        if n == 4 and p == 3 and kind == "all Hadamard": continue
        chk = (lambda M: range(M)) if (n == 3 or p == 2) else (lambda M: random.sample(range(M), 25))
        M, B, eps, ballp, rs, ws, mz, rk = run(n, p, kind, chk)
        print(f"  {2 * n} qubits, p = {p}, Clifford {kind}: M = {M}, B = {B}; largest row sum {rs:.3f} <= entrywise bound {ws:.3f} <= 1 + B(eps^2 + 2 p_ball) = {1 + B * (eps * eps + 2 * ballp):.2f}; "
              f"zero-flip terms per row at most {mz} (<= B); rank {rk} >= M / row sum = {M / rs:.1f}")

print("K3")
H2 = lambda x: -x * log2(x) - (1 - x) * log2(1 - x)
print(f"  version 2: H2(0.11) = {H2(0.11):.6f} < 1/2; 2 H2(0.055) = {2 * H2(0.055):.6f} < 1; exponent {2 * H2(0.055) - H2(0.11):.5f}; B/2^n <= 2^(-{(1 - 2 * H2(0.11)):.6f} n)")
for (lgn, a) in ((10, 3), (20, 3), (20, 6)):
    n = 2 ** lgn; t = n // (a * lgn); R = n ** a
    logB = t * log2(e * R / t)
    print(f"  version 1, n = 2^{lgn}, a = {a}: t = {t}; log2 B <= {logB / n:.4f} n (1 - 1/a = {1 - 1 / a:.4f}); log2(B eps^2) <= {(logB - n + 2 + 2 * (a - 1) * lgn) / n:.4f} n")
