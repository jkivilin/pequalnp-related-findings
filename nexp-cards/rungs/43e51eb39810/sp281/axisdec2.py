#!/usr/bin/env python3
"""SP281, card 43e51eb39810 (self-contained; python3 -I axisdec2.py n m delta attack trials seed).
Two-level local decoder for  y -> (q^n zeros, l(F_y(w)), w in F^n),  F = GF(2^m), l = lowest coordinate bit.
 Hadamard step: on the axis line {w_{-s} fixed} the bits are t -> l(A) + l(tB); nearest RM(1,m) word gives B = dF/dw_s.
 G_s(c), c in F^{n-1} (coordinate s unused): split the other coordinates into halves T1, T2; outer line c + t v (v on T1),
   each outer point by an inner line moving T2 (w on T2); bottom points c + t v + t' w are uniform for EVERY c;
   Berlekamp-Welch on both levels (degrees <= |T1|, |T2| <= n/2); majority over R rounds.
 y_b = r(p) + sum_s l((b_s + p_s) G_s(c_s)),  p uniform, c_s = (b_1..b_{s-1}, ., p_{s+1}..p_n);  flip from the zero half.
Attacks on a delta fraction of the second half (plus delta on the zero half):
  random   : random positions;
  lines    : whole axis lines replaced by the RM(1,m) word with a wrong derivative (B+1), directions spread;
  lines1   : the same, all in direction 1 (the direction of the first telescoping step);
  boolean  : the points with the most Boolean coordinates (the region next to the targets), up to the budget;
  slice    : points with w_1 = w_2 = 0, then w_1 = 0, ... (axis-aligned slices), up to the budget."""
import sys, random, itertools
import numpy as np
n = int(sys.argv[1]); m = int(sys.argv[2]); delta = float(sys.argv[3]); attack = sys.argv[4]
trials = int(sys.argv[5]) if len(sys.argv) > 5 else 20; seed = int(sys.argv[6]) if len(sys.argv) > 6 else 1
R = 3
rng = random.Random(seed); nrng = np.random.default_rng(seed)
IRR = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101}
q = 1 << m; P = IRR[m]
MUL = [[0] * q for _ in range(q)]
for a in range(q):
    for b in range(q):
        r = 0; x, y = a, b
        while y:
            if y & 1: r ^= x
            y >>= 1; x <<= 1
            if x >> m & 1: x ^= P
        MUL[a][b] = r
INV = [0] * q
for a in range(1, q):
    INV[a] = next(b for b in range(1, q) if MUL[a][b] == 1)
ell = lambda z: z & 1
MULnp = np.array(MUL, dtype=np.int64)
y = {b: rng.randrange(2) for b in itertools.product((0, 1), repeat=n)}
grids = np.indices((q,) * n).reshape(n, -1).T
vals = np.zeros(len(grids), dtype=np.int64)
for b, yb in y.items():
    if not yb: continue
    term = np.ones(len(grids), dtype=np.int64)
    for j in range(n):
        term = MULnp[term, grids[:, j] if b[j] else grids[:, j] ^ 1]
    vals ^= term
N2 = q ** n
code2 = (vals & 1).astype(np.int8)
flip = rng.randrange(2)
recv0 = np.full(N2, flip, dtype=np.int8); recv2 = code2 ^ flip
budget = int(delta * N2)
weights = q ** np.arange(n - 1, -1, -1)
def lineidx(s, pt):
    base = sum(int(pt[j]) * int(weights[j]) for j in range(n) if j != s)
    return base + np.arange(q) * int(weights[s])
if attack == "random":
    recv2[nrng.choice(N2, budget, replace=False)] ^= 1
elif attack in ("lines", "lines1"):
    used = 0
    while used + q // 2 <= budget:
        s = 0 if attack == "lines1" else rng.randrange(n); pt = [rng.randrange(q) for _ in range(n)]
        idx = lineidx(s, pt)
        # replace by the word for (a, B + 1): flips exactly the t with l(t) = 1
        flipmask = np.array([ell(t) for t in range(q)], dtype=np.int8)
        recv2[idx] ^= flipmask; used += q // 2
elif attack == "boolean":
    nb = (grids <= 1).sum(axis=1)
    order = np.lexsort((nrng.random(N2), -nb))
    recv2[order[:budget]] ^= 1
elif attack == "slice":
    key = (grids[:, 0] == 0).astype(int) * 2 + (grids[:, 1] == 0).astype(int)
    order = np.lexsort((nrng.random(N2), -key))
    recv2[order[:budget]] ^= 1
recv0[nrng.choice(N2, budget, replace=False)] ^= 1
fl = None
def read2(pt):
    return int(recv2[int(np.dot(pt, weights))]) ^ fl
HCALLS = [0]
def hadamard(s, pt):
    HCALLS[0] += 1
    bits = recv2[lineidx(s, pt)] ^ fl
    best = None
    for B in range(q):
        d0 = sum(int(bits[t]) ^ ell(MUL[t][B]) for t in range(q))
        d = min(d0, q - d0)
        if best is None or d < best[0]: best = (d, B)
    return best[1]
def solve(A, bvec):
    """Gaussian elimination over GF(q); returns one solution or None."""
    A = [row[:] + [bb] for row, bb in zip(A, bvec)]; rows, cols = len(A), len(A[0]) - 1
    piv = []; r = 0
    for c in range(cols):
        pr = next((i for i in range(r, rows) if A[i][c]), None)
        if pr is None: continue
        A[r], A[pr] = A[pr], A[r]
        iv = INV[A[r][c]]; A[r] = [MUL[iv][v] for v in A[r]]
        for i in range(rows):
            if i != r and A[i][c]:
                f = A[i][c]; A[i] = [vi ^ MUL[f][vr] for vi, vr in zip(A[i], A[r])]
        piv.append(c); r += 1
    if any(A[i][cols] for i in range(r, rows)): return None
    x = [0] * cols
    for i, c in enumerate(piv): x[c] = A[i][cols]
    return x
def peval(co, x):
    r = 0
    for c in reversed(co): r = MUL[r][x] ^ c
    return r
def bw0(pairs, k):
    """Berlekamp-Welch: polynomial of degree < k agreeing with pairs up to e = (N-k)//2 errors; value at 0 (None if fail)."""
    N = len(pairs)
    for e in range((N - k) // 2, -1, -1):
        # unknowns: E_0..E_{e-1} (E monic degree e), Q_0..Q_{e+k-1}; equation Q(x) = y (E(x)), char 2
        A = []; bvec = []
        for x, yv in pairs:
            row = []; xp = 1
            for i in range(e): row.append(MUL[yv][xp]); xp = MUL[xp][x]
            rhs = MUL[yv][xp]                         # y x^e
            xp = 1; qrow = []
            for i in range(e + k): qrow.append(xp); xp = MUL[xp][x]
            A.append(row + qrow); bvec.append(rhs)
        sol = solve(A, bvec)
        if sol is None: continue
        E = sol[:e] + [1]; Q = sol[e:]
        # divide Q by E
        Q = Q[:]; f = [0] * (len(Q) - len(E) + 1) if len(Q) >= len(E) else [0]
        for i in range(len(Q) - len(E), -1, -1):
            c = Q[i + len(E) - 1]; f[i] = c
            for j in range(len(E)): Q[i + j] ^= MUL[c][E[j]]
        if any(Q): continue
        if sum(1 for x, yv in pairs if peval(f, x) != yv) <= (N - k) // 2: return peval(f, 0)
    return None
def Gval(s, c):
    others = [j for j in range(n) if j != s]
    T1 = others[: len(others) // 2]; T2 = others[len(others) // 2:]
    outs = []
    for _ in range(R):
        v = [0] * n; w = [0] * n
        for j in T1: v[j] = rng.randrange(q)
        for j in T2: w[j] = rng.randrange(q)
        outer = []
        for t in range(1, q):
            inner = []
            for t2 in range(1, q):
                pt = [c[j] ^ MUL[t][v[j]] ^ MUL[t2][w[j]] for j in range(n)]
                inner.append((t2, hadamard(s, pt)))
            g = bw0(inner, len(T2) + 1)
            outer.append((t, -1 if g is None else g))
        outs.append(bw0(outer, len(T1) + 1))
    return max(set(outs), key=outs.count)
def decode(b):
    p = [rng.randrange(q) for _ in range(n)]
    bit = read2(p)
    for s in range(n):
        c = [b[j] if j < s else p[j] for j in range(n)]
        G = Gval(s, c)
        if G is None: G = 0
        bit ^= ell(MUL[b[s] ^ p[s]][G])
    return bit
K = 31
fl = int(sum(int(recv0[rng.randrange(N2)]) for _ in range(K)) > K // 2)
ok = 0
for _ in range(trials):
    b = rng.choice(list(y.keys()))
    votes = [decode(b) for _ in range(3)]
    ok += (max(set(votes), key=votes.count) == y[b])
err = int((recv2 != (code2 ^ flip)).sum())
print(f"n={n} q={q} attack={attack} delta={delta}: second-half errors {err / N2:.4f}; flip ok {fl == flip}; {ok}/{trials} correct; {HCALLS[0] // (3 * trials)} axis-line decodes per run")
