#!/usr/bin/env python3
"""SP281, card 43e51eb39810 (self-contained; python3 -I axisdec.py n m delta trials seed).
Local decoder for the code  y -> (q^n zeros, l(F_y(w)) for w in F^n),  F = GF(2^m), l = lowest coordinate bit
(F2-linear, l(1) = 1), F_y the multilinear extension (F2 coefficients).
Decoder (for q >= (1+g) n):
  0. global flip: majority of K samples of the zero half;
  1. axis oracle: on the line {w : w_{-i} = u_{-i}} the bits are t -> l(A) + l(t B) (RM(1,m) codeword);
     nearest codeword gives B = dF/dw_i (u_{-i}), a full field element;
  2. G_i(c): RS-decode s -> G_i(c + s v), deg <= n-1, from the axis oracle at s != 0 (v random, v_i = 0);
  3. y_b = r(p) + sum_s l((b_s + p_s) * G_s(c_s)),  p random, c_s = (b_1..b_{s-1}, *, p_{s+1}..p_n).
Simulation with RANDOM corruption of a delta fraction of all 2 q^n positions (plus a random global flip);
it checks the algebra, not adversarial tolerance (that is the hand proof)."""
import sys, random, itertools
import numpy as np
n = int(sys.argv[1]) if len(sys.argv) > 1 else 3
m = int(sys.argv[2]) if len(sys.argv) > 2 else 5
delta = float(sys.argv[3]) if len(sys.argv) > 3 else 0.02
trials = int(sys.argv[4]) if len(sys.argv) > 4 else 20
seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
rng = random.Random(seed); nrng = np.random.default_rng(seed)
IRR = {3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011}
q = 1 << m; P = IRR[m]
MUL = np.zeros((q, q), dtype=np.int64)
for a in range(q):
    for b in range(q):
        r = 0; x, y = a, b
        while y:
            if y & 1: r ^= x
            y >>= 1; x <<= 1
            if x >> m & 1: x ^= P
        MUL[a, b] = r
INV = [0] * q
for a in range(1, q):
    for b in range(1, q):
        if MUL[a, b] == 1: INV[a] = b
mul = lambda a, b: int(MUL[a, b])
ell = lambda z: z & 1
# message and codeword
y = {b: rng.randrange(2) for b in itertools.product((0, 1), repeat=n)}
# F(w) = sum_b y_b prod_j (w_j if b_j else 1 + w_j)
grids = np.indices((q,) * n).reshape(n, -1).T          # all points, row-major
vals = np.zeros(len(grids), dtype=np.int64)
for b, yb in y.items():
    if not yb: continue
    term = np.ones(len(grids), dtype=np.int64)
    for j in range(n):
        col = grids[:, j] if b[j] else grids[:, j] ^ 1
        term = MUL[term, col]
    vals ^= term
code2 = (vals & 1).astype(np.int8)                     # second half
flip = rng.randrange(2)
N2 = q ** n
recv0 = np.zeros(N2, dtype=np.int8) ^ flip
recv2 = code2 ^ flip
# random corruption of a delta fraction of all 2 q^n positions
bad = nrng.random(2 * N2) < delta
recv0 = recv0 ^ bad[:N2].astype(np.int8); recv2 = recv2 ^ bad[N2:].astype(np.int8)
def idx(w):
    r = 0
    for c in w: r = r * q + c
    return r
queries = [0]
def read2(w):
    queries[0] += 1
    return int(recv2[idx(w)]) ^ fl
def axis(i, u):
    """nearest RM(1,m) codeword t -> a + l(t B) on the axis line through u in direction i; returns B."""
    bits = []
    for t in range(q):
        w = list(u); w[i] = t; bits.append(read2(w))
    best = None
    for B in range(q):
        d0 = sum(bits[t] ^ ell(mul(t, B)) for t in range(q))
        for a, d in ((0, d0), (1, q - d0)):
            if best is None or d < best[0]: best = (d, a, B)
    return best[2]
def interp_eval0(pts):
    """Lagrange: value at 0 of the polynomial through pts [(s, val)]."""
    tot = 0
    for k, (sk, vk) in enumerate(pts):
        num, den = 1, 1
        for l2, (sl, _) in enumerate(pts):
            if l2 != k: num = mul(num, sl); den = mul(den, sk ^ sl)
        tot ^= mul(vk, mul(num, INV[den]))
    return tot
def poly_eval(pts, s0):
    tot = 0
    for k, (sk, vk) in enumerate(pts):
        num, den = 1, 1
        for l2, (sl, _) in enumerate(pts):
            if l2 != k: num = mul(num, s0 ^ sl); den = mul(den, sk ^ sl)
        tot ^= mul(vk, mul(num, INV[den]))
    return tot
def rs_decode0(pairs, deg):
    """unique decoding by exhaustive consistency (small q): find poly of degree <= deg agreeing with most pairs;
    via random (deg+1)-subsets; return its value at 0."""
    best = None
    for _ in range(60):
        sub = rng.sample(pairs, deg + 1)
        agree = sum(1 for (s, v) in pairs if poly_eval(sub, s) == v)
        if best is None or agree > best[0]: best = (agree, sub)
    return interp_eval0(best[1])
def Gval(i, c, R=3):
    outs = []
    for _ in range(R):
        v = [rng.randrange(q) for _ in range(n)]; v[i] = 0
        pairs = []
        for s in range(1, q):
            w = [c[j] ^ mul(s, v[j]) for j in range(n)]
            pairs.append((s, axis(i, w)))
        outs.append(rs_decode0(pairs, n - 1))
    return max(set(outs), key=outs.count)
def decode(b):
    p = [rng.randrange(q) for _ in range(n)]
    bit = read2(p)
    for s in range(n):
        c = [b[j] if j < s else p[j] for j in range(n)]      # coordinate s ignored by Gval(s, .)
        G = Gval(s, c)
        bit ^= ell(mul(b[s] ^ p[s], G))
    return bit
K = 31
fl = int(sum(int(recv0[rng.randrange(N2)]) for _ in range(K)) > K // 2)
ok = 0
for _ in range(trials):
    b = rng.choice(list(y.keys()))
    queries[0] = 0
    votes = [decode(b) for _ in range(5)]
    ok += (max(set(votes), key=votes.count) == y[b])
print(f"n={n} q={q} delta={delta}: flip found {fl == flip}; {ok}/{trials} bits correct; "
      f"{queries[0]} queries per decoded bit (5 runs); actual error fraction {bad.mean():.4f}")
