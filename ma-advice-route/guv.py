#!/usr/bin/env python3
"""Project 180 (post 20344834): exact small checks of the shared all-seeds machinery and the decoding.

C1  Vanishing polynomials of nested binary subspaces: P_(j+1) = P_j^2 + P_j(v_j) P_j vanishes exactly on
    the span, is additive, and has at most j+2 nonzero coefficients.
C2  Additive FFT by division by P_(j-1) and recursion on the two cosets with V + cU: equals naive
    evaluation on the whole field; the inverse recovers the coefficients; field multiplications counted
    against Q log2(Q)^2.
C3  Squaring modulo E through evaluation/interpolation and the reversed reciprocal: equals the naive
    remainder; the K-stage chain f_(j+1) = f_j^2 mod E evaluated at all field points equals naive.
C4  The condenser at h = 2 in characteristic 2, exhaustively over GF(8), degree <= 1, two stages:
    (i) GUV Lemma 3.1 (ECCC version): for every set S of at most 3 outputs, at most 3 messages have
    Pr_y[C(f,y) in S] > eps = 1/4; (ii) the expander form used in the post: every set of at most 4
    messages has at least (q - (R-1)K) = 6 times as many neighbours (y, f_0(y), f_1(y)).
C5  Random-line decoding with one bit per position: XOR over t != 0 of l(F_y(i + t v)) = y_i for
    q = 4, n = 2 (all tables, addresses, directions) and q = 8, n = 3 (sampled tables)."""
import itertools, random, sys
from math import log2
sys.path.insert(0, ".")
from lemma_core import GF
random.seed(180)
par = lambda x: bin(x).count("1") & 1
MUL = 0
class Fld(GF):
    def m(self, a, b):
        global MUL; MUL += 1
        return self.mul(a, b)
def peval(F, f, x):
    acc = 0
    for c in reversed(f): acc = F.mul(acc, x) ^ c
    return acc
def pmul_naive(F, a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): out[i + j] ^= F.mul(x, y)
    return out

def setup(r):
    F = Fld(r); P = [[0, 1]]                                    # P_0 = X; basis v_j = 2^j
    for j in range(r):
        pj = P[-1]; c = peval(F, pj, 1 << j); sq = [0] * (2 * len(pj) - 1)
        for i, x in enumerate(pj): sq[2 * i] = F.mul(x, x)      # squaring is coefficientwise in characteristic 2
        nxt = [s ^ F.mul(c, (pj[i] if i < len(pj) else 0)) for i, s in enumerate(sq)]
        P.append(nxt)
    return F, P
def divide(F, f, p):                                            # sparse long division by a monic p
    f = f[:]; dp = len(p) - 1; nz = [(i, c) for i, c in enumerate(p[:-1]) if c]; U = [0] * max(1, len(f) - dp)
    for i in range(len(f) - 1, dp - 1, -1):
        c = f[i]
        if c:
            U[i - dp] = c; f[i] = 0
            for (k, pc) in nz: f[i - dp + k] ^= F.m(c, pc)
    return U, f[:dp]
def afft(F, P, f, j, beta):
    if j == 0: return [f[0]]
    half = 1 << (j - 1); f = f + [0] * ((1 << j) - len(f))
    U, V = divide(F, f, P[j - 1]); U = U + [0] * (half - len(U))
    c0 = peval(F, P[j - 1], beta); c1 = c0 ^ peval(F, P[j - 1], half)
    lo = afft(F, P, [v ^ F.m(c0, u) for u, v in zip(U, V)], j - 1, beta)
    hi = afft(F, P, [v ^ F.m(c1, u) for u, v in zip(U, V)], j - 1, beta ^ half)
    return lo + hi
def iafft(F, P, vals, j, beta):
    if j == 0: return [vals[0]]
    half = 1 << (j - 1); W0 = iafft(F, P, vals[:half], j - 1, beta); W1 = iafft(F, P, vals[half:], j - 1, beta ^ half)
    c0 = peval(F, P[j - 1], beta); c1 = c0 ^ peval(F, P[j - 1], half); inv = F.inv(c0 ^ c1)
    U = [F.m(inv, a ^ b) for a, b in zip(W0, W1)]; V = [a ^ F.m(c0, u) for a, u in zip(W0, U)]
    out = V + [0] * half
    for i, u in enumerate(U):
        if u:
            for k, pc in enumerate(P[j - 1]):
                if pc: out[i + k] ^= F.m(u, pc)
    return out

print("C1")
for r in (3, 4, 5):
    F, P = setup(r)
    for j in range(r + 1):
        roots = [x for x in range(1 << r) if peval(F, P[j], x) == 0]; assert roots == list(range(1 << j))
        assert sum(1 for c in P[j] if c) <= j + 1 and all((i & (i - 1)) == 0 for i, c in enumerate(P[j]) if c and i)
        for _ in range(20):
            x, y = random.randrange(1 << r), random.randrange(1 << r); assert peval(F, P[j], x ^ y) == peval(F, P[j], x) ^ peval(F, P[j], y)
print("  GF(8), GF(16), GF(32): P_j vanishes exactly on the span of the first j basis vectors, is additive, with at most j+1 terms (all at powers of X)")

print("C2")
for r in (3, 4, 5):
    F, P = setup(r); Q = 1 << r; worst = 0
    for trial in range(20):
        f = [random.randrange(Q) for _ in range(Q)]; MUL = 0
        vals = afft(F, P, f, r, 0); cost = MUL; assert vals == [peval(F, f, x) for x in range(Q)]
        MUL = 0; back = iafft(F, P, vals, r, 0); cost2 = MUL; assert back == f; worst = max(worst, cost, cost2)
    print(f"  GF(2^{r}): evaluation on the whole field and its inverse agree with naive on 20 polynomials; at most {worst} multiplications, Q log2(Q)^2 = {Q * r * r}")

print("C3")
F, P = setup(5); Q = 32; R = 5; K = 4
def find_irreducible(F, R):
    while True:
        E = [random.randrange(Q) for _ in range(R)] + [1]
        if all(peval(F, E, x) for x in range(Q)):
            # degree 5: irreducible iff no root and no quadratic factor; test by brute force over monic quadratics
            ok = True
            for a in range(Q):
                for b in range(Q):
                    rem = E[:]; d = [b, a, 1]
                    for i in range(R, 1, -1):
                        c = rem[i]
                        if c:
                            for k2 in range(3): rem[i - 2 + k2] ^= F.mul(c, d[k2])
                    if not any(rem[:2]): ok = False; break
                if not ok: break
            if ok: return E
E = find_irreducible(F, R)
revE = E[::-1]; rinv = [0] * (R - 1)                             # inverse of rev(E) modulo X^(R-1); rev(E) has constant term 1
rinv[0] = 1
for i in range(1, R - 1): rinv[i] = [0, 0][0] ^ (lambda s: s)(0)
for i in range(1, R - 1):
    acc = 0
    for k2 in range(1, i + 1): acc ^= F.mul(revE[k2], rinv[i - k2])
    rinv[i] = acc
def fmul(a, b):                                                  # product through evaluation and interpolation on the whole field
    va = afft(F, P, a + [0] * (Q - len(a)), 5, 0); vb = afft(F, P, b + [0] * (Q - len(b)), 5, 0)
    return iafft(F, P, [F.m(x, y) for x, y in zip(va, vb)], 5, 0)
def sqmod(f):
    g = fmul(f, f)[:2 * R - 1]; rg = g[::-1]
    qrev = fmul(rg[:R - 1], rinv)[:R - 1]; quo = qrev[::-1]
    qe = fmul(quo, E)[:2 * R - 1]; rem = [x ^ y for x, y in zip(g, qe)]
    assert not any(rem[R:]); return rem[:R]
def sqmod_naive(f):
    g = pmul_naive(F, f, f)
    for i in range(len(g) - 1, R - 1, -1):
        c = g[i]
        if c:
            for k2 in range(R + 1): g[i - R + k2] ^= F.mul(c, E[k2])
    return g[:R]
for trial in range(30):
    f = [random.randrange(Q) for _ in range(R)]; chain = [f]; MUL = 0
    for j in range(K - 1): chain.append(sqmod(chain[-1])); assert chain[-1] == sqmod_naive(chain[-2])
    table = [afft(F, P, fj + [0] * (Q - R), 5, 0) for fj in chain]; cost = MUL
    for a in range(Q): assert [t[a] for t in table] == [peval(F, fj, a) for fj in chain]
print(f"  GF(32), R = 5, K = 4, 30 messages: squaring modulo E by reversed reciprocal = naive remainder; all K stages at all Q seeds = naive; {cost} multiplications per message for the shared computation "
      f"(K Q log2(Q)^2 = {K * Q * 25}; separate naive evaluation would cost about K Q R = {K * Q * R} after the squarings)")

print("C4")
F8 = Fld(3); q = 8
E8 = next([c, 1, 1] for c in range(1, 8) if all(peval(F8, [c, 1, 1], x) for x in range(8)))     # Y^2 + Y + c irreducible
msgs = [(a, b) for a in range(8) for b in range(8)]              # f = a + bY
def f1(f):
    g = pmul_naive(F8, list(f), list(f))                         # degree <= 2
    c = g[2]; return (g[0] ^ F8.mul(c, E8[0]), g[1] ^ F8.mul(c, E8[1]))
outs = {}
for f in msgs:
    g = f1(f); outs[f] = [(peval(F8, list(f), y), peval(F8, list(g), y)) for y in range(8)]
allz = [(a, b) for a in range(8) for b in range(8)]; worstbad = 0; nsets = 0
codes = {f: [o[0] * 8 + o[1] for o in outs[f]] for f in msgs}
for size in (1, 2, 3):
    for S in itertools.combinations(range(64), size):
        Ss = set(S); bad = 0
        for f in msgs:
            if sum(1 for c in codes[f] if c in Ss) > 2: bad += 1
        assert bad <= 3; worstbad = max(worstbad, bad); nsets += 1
print(f"  (i) GF(8), h = 2, two stages, eps = 1/4: for all {nsets} sets S of at most 3 outputs, at most {worstbad} <= 3 messages have Pr_y[C(f, y) in S] > eps")
nb = {f: frozenset(y * 64 + c for y, c in enumerate(codes[f])) for f in msgs}; worstexp = 99.0; nsets = 0
for size in (1, 2, 3, 4):
    for T in itertools.combinations(msgs, size):
        u = set()
        for f in T: u |= nb[f]
        assert len(u) >= 6 * size; worstexp = min(worstexp, len(u) / size); nsets += 1
print(f"  (ii) all {nsets} sets of at most 4 messages: at least 6 = q - (R-1)K neighbours per message (least ratio {worstexp:.2f})")

print("C5")
def mle(F, y, n, w):                                             # multilinear extension of the table y at the point w in F^n
    acc = 0
    for x in range(1 << n):
        if (y >> x) & 1:
            term = 1
            for i in range(n):
                term = F.mul(term, w[i] if (x >> i) & 1 else w[i] ^ 1)
                if not term: break
            acc ^= term
    return acc
for (r, n, tables) in ((2, 2, range(16)), (3, 3, [random.getrandbits(8) for _ in range(12)])):
    Fq = GF(r) if r > 2 else None
    if r == 2:
        class G4:
            def mul(self, a, b):
                r_ = 0
                while b:
                    if b & 1: r_ ^= a
                    b >>= 1; a <<= 1
                    if a & 4: a ^= 7
                return r_
        Fq = G4()
    q = 1 << r; ell = lambda z: (z >> (r - 1)) & 1 ^ (z & 1) if r > 2 else z & 1    # a linear functional with l(1) = 1
    assert ell(1) == 1 and all(ell(a ^ b) == ell(a) ^ ell(b) for a in range(q) for b in range(q))
    cnt = 0
    for y in tables:
        for i in range(1 << n):
            ib = [(i >> k) & 1 for k in range(n)]
            for v in itertools.product(range(q), repeat=n):
                acc = 0
                for t in range(1, q): acc ^= ell(mle(Fq, y, n, [ib[k] ^ Fq.mul(t, v[k]) for k in range(n)]))
                assert acc == (y >> i) & 1; cnt += 1
    print(f"  q = {q}, n = {n}: {cnt} (table, address, direction) triples, the punctured line sum of l(F_y) equals y_i")
