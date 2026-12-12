#!/usr/bin/env python3
"""Project 193 (post 20347018): the soft-decision local decoder at toy size, and the constants.

O1  The charge inequality, exhaustively for the Hadamard code of length 16: for every received word
    and every true symbol, the expected charge under a uniform threshold (1 per erasure, 2 per
    retained error) is at most 4 e, e the true inner error rate.
O2  The curve w(t) = x + tU + t^2 V: for distinct nonzero t, t' the map (U, V) -> (w(t), w(t')) is a bijection
    (determinant t t' (t' - t)), over GF(64).
O3  The decoder end to end over GF(64), m = 2 (outer length 63, degree <= 4, inner length 64): random
    f, random curves, noise with mean bit error below 0.23 of three kinds (independent flips; some
    symbols replaced by other codewords; heavy noise concentrated on a third of the symbols).  All
    threshold patterns, Berlekamp-Welch with budget floor((l - 2m - 1)/2), division, validation
    against the whole word; the validated candidate is unique and gives F(x).
O4  The constants: Chebyshev, 0.92 (q - 1) < q - 1 - 2m, the distance 0.46, the partition numbers."""
import itertools, random
from math import log2
random.seed(193)
par = lambda x: bin(x).count("1") & 1

print("O1")
worst = 0.0
for recv in range(1 << 16):
    # distances to the 16 Hadamard words: word of symbol s has bit par(s & v) at position v
    f = [1 - 2 * ((recv >> v) & 1) for v in range(16)]; h = 1
    while h < 16:
        for i in range(0, 16, 2 * h):
            for j in range(i, i + h):
                a, b = f[j], f[j + h]; f[j], f[j + h] = a + b, a - b
        h *= 2
    dist = [(16 - c) // 2 for c in f]                            # distance to the word of symbol s
    best = min(range(16), key=lambda s: dist[s]); rho = dist[best] / 16; beta = max(0.0, 1 - 4 * rho)
    for true in range(16):
        e = dist[true] / 16
        charge = (1 - beta) if dist[true] == dist[best] and true == best else (1 + beta)
        if dist[true] == dist[best] and true != best: charge = 1 + beta     # a tie decoded to the other word counts as wrong
        assert charge <= 4 * e + 1e-12; worst = max(worst, charge - 4 * e)
print(f"  all 65536 received words x 16 true symbols: expected charge <= 4e (largest value of charge - 4e: {worst:.3f}; ties decoded to another word included)")

# ---------- GF(64) ----------
POLY = 0b1000011; EXP = [0] * 126; LOG = [0] * 64; x = 1
for i in range(63):
    EXP[i] = x; LOG[x] = i; x <<= 1
    if x & 64: x ^= POLY
for i in range(63, 126): EXP[i] = EXP[i - 63]
def mul(a, b): return 0 if a == 0 or b == 0 else EXP[LOG[a] + LOG[b]]
def inv(a): return EXP[63 - LOG[a]]
Q = 64

print("O2")
for (t, t2) in [(1, 2), (3, 7), (5, 61), (17, 44)]:
    det = mul(t, mul(t2, t2)) ^ mul(mul(t, t), t2); assert det == mul(mul(t, t2), t ^ t2) and det != 0
    imgs = {(mul(t, U) ^ mul(mul(t, t), V), mul(t2, U) ^ mul(mul(t2, t2), V)) for U in range(Q) for V in range(Q)}
    assert len(imgs) == Q * Q
print("  four pairs of distinct nonzero parameters: determinant t t'(t' - t) != 0 and (U, V) -> (tU + t^2 V, t'U + t'^2 V) is a bijection (per coordinate)")

print("O3")
M = 2
def F_ext(f, w):                                                 # multilinear extension of f: {0,1}^2 -> {0,1} at w in GF(64)^2
    acc = 0
    for xb in range(1 << M):
        if f[xb]:
            term = 1
            for i in range(M): term = mul(term, w[i] if (xb >> i) & 1 else w[i] ^ 1)
            acc ^= term
    return acc
def peval(P, t):
    acc = 0
    for c in reversed(P): acc = mul(acc, t) ^ c
    return acc
def solve(rows, rhs, nvar):
    A = [r[:] + [b] for r, b in zip(rows, rhs)]; piv = []; r0 = 0
    for c in range(nvar):
        p = next((i for i in range(r0, len(A)) if A[i][c]), None)
        if p is None: continue
        A[r0], A[p] = A[p], A[r0]; iv = inv(A[r0][c]); A[r0] = [mul(iv, v) for v in A[r0]]
        for i in range(len(A)):
            if i != r0 and A[i][c]:
                fct = A[i][c]; A[i] = [v ^ mul(fct, w2) for v, w2 in zip(A[i], A[r0])]
        piv.append(c); r0 += 1
    if any(A[i][nvar] for i in range(r0, len(A))): return None
    sol = [0] * nvar
    for i, c in enumerate(piv): sol[c] = A[i][nvar]
    return sol
def pdiv(A, E):
    A = A[:]; dE = len(E) - 1; quo = [0] * max(1, len(A) - dE)
    for i in range(len(A) - 1, dE - 1, -1):
        c = mul(A[i], inv(E[dE]))
        if c:
            quo[i - dE] = c
            for k2 in range(dE + 1): A[i - dE + k2] ^= mul(c, E[k2])
    return quo, any(A[:dE])
def hadamard_decode(bits):                                       # bits: 64-bit received word; returns (symbol, distance)
    f = [1 - 2 * ((bits >> v) & 1) for v in range(Q)]; h = 1
    while h < Q:
        for i in range(0, Q, 2 * h):
            for j in range(i, i + h):
                a, b = f[j], f[j + h]; f[j], f[j + h] = a + b, a - b
        h *= 2
    s = max(range(Q), key=lambda k: f[k]); return s, (Q - f[s]) // 2
def hword(s): return sum(par(s & v) << v for v in range(Q))
def decode(received):
    """received: dict t -> 64-bit word for t = 1..63; returns the list of validated candidate polynomials"""
    sym = {}; dist = {}
    for t, wd in received.items(): sym[t], dist[t] = hadamard_decode(wd)
    betas = sorted({max(0.0, 1 - 4 * dist[t] / Q) for t in received}); cands = []; tried = 0
    for thr in [-1.0] + betas:                                   # retain symbols with beta > thr
        kept = [t for t in received if max(0.0, 1 - 4 * dist[t] / Q) > thr]; l = len(kept); u = (l - 2 * M - 1) // 2
        if l - 2 * M - 1 < 0: continue
        tried += 1
        nA = 2 * M + u + 1; rows = []; rhs = []
        for t in kept:
            pw = [1]
            for _ in range(max(nA, u + 1)): pw.append(mul(pw[-1], t))
            rows.append([mul(sym[t], pw[k2]) for k2 in range(u)] + [pw[k2] for k2 in range(nA)]); rhs.append(mul(sym[t], pw[u]))
        sol = solve(rows, rhs, u + nA)
        if sol is None: continue
        E = sol[:u] + [1]; A = sol[u:]
        P, rem = pdiv(A, E)
        if rem: continue
        P = (P + [0] * (2 * M + 1))[:2 * M + 1] if all(c == 0 for c in P[2 * M + 1:]) else None
        if P is None: continue
        errs = sum(bin(received[t] ^ hword(peval(P, t))).count("1") for t in received)
        if errs < 0.23 * 63 * Q and P not in cands: cands.append(P)
    return cands, tried
results = {}
for trial in range(18):
    kind = ("independent flips", "replaced symbols", "concentrated noise")[trial % 3]
    f = [random.randrange(2) for _ in range(1 << M)]; xb = random.randrange(1 << M); xpt = [(xb >> i) & 1 for i in range(M)]
    U = [random.randrange(Q) for _ in range(M)]; V = [random.randrange(Q) for _ in range(M)]
    true = {}; received = {}; total_err = 0
    ts = list(range(1, Q)); bad = set(random.sample(ts, 21 if kind != "independent flips" else 0))
    for t in ts:
        w = [xpt[i] ^ mul(t, U[i]) ^ mul(mul(t, t), V[i]) for i in range(M)]; true[t] = F_ext(f, w); wd = hword(true[t])
        if kind == "independent flips": noise = sum(1 << v for v in range(Q) if random.random() < 0.21)
        elif kind == "replaced symbols": noise = (hword(true[t] ^ random.randrange(1, Q)) ^ wd) if t in bad and random.random() < 0.6 else sum(1 << v for v in range(Q) if random.random() < 0.08)
        else: noise = sum(1 << v for v in range(Q) if random.random() < (0.47 if t in bad else 0.09))
        received[t] = wd ^ noise; total_err += bin(noise).count("1")
    rate = total_err / (63 * Q)
    if rate >= 0.23: continue
    cands, tried = decode(received)
    ok = len(cands) == 1 and all(peval(cands[0], t) == true[t] for t in ts) and cands[0][0] == f[xb]
    outer_err = sum(1 for t in ts if hadamard_decode(received[t])[0] != true[t])
    results.setdefault(kind, []).append((rate, outer_err, tried, ok)); assert ok
for kind, rs in results.items():
    print(f"  {kind}: {len(rs)} runs, mean bit error {min(r[0] for r in rs):.3f}..{max(r[0] for r in rs):.3f}, inner decoding wrong on {min(r[1] for r in rs)}..{max(r[1] for r in rs)} of 63 symbols; "
          f"exactly one validated candidate in every run, equal to the true curve polynomial, value at 0 = f(x)")

print("O4")
print(f"  Chebyshev: Pr[mean >= 0.23] <= (1/(4(q-1))) / (0.23 - 2/9)^2 = {1 / (4 * (0.23 - 2 / 9) ** 2):.0f}/(q-1), below 1/3 for q above about {3 / (4 * (0.23 - 2 / 9) ** 2):.0f}")
print(f"  4 * 0.23 = 0.92; 0.92 (q-1) <= q - 1 - 2m needs 2m <= 0.08 (q-1), true for q >= 256 m (and for q = 64, m = 2 here)")
print(f"  distance of the concatenated code >= (1 - 2m/(q-1))/2 > 0.46 = 2 * 0.23")
print(f"  partition: 3*(2/9) + 12*(7/9) = {3 * 2 / 9 + 12 * 7 / 9:.4f}; log2(2 * 10^8 / (3^8 * 2^15)) = {log2(2 * 10 ** 8 / (3 ** 8 * 2 ** 15)):.4f}; 3^(1/2) * 12^(15/2) = 3^8 * 2^15: {abs(0.5 * log2(3) + 7.5 * log2(12) - (8 * log2(3) + 15)) < 1e-9}")
