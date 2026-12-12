#!/usr/bin/env python3
"""Project 184 (post 20345796): exact small checks and a toy implementation of the recognizer.

J1  The binomial modulus: for (Q, M) with M = 2^r - 1 | Q - 1 the least b with M(Q-1) | Q^b - 1 is M
    (integer check, including realistic sizes); over GF(16) and GF(32), Z^M - c has no root and
    Z^(Q^b) = Z modulo it first at b = M.
J2  The column formula: (f^(H^s) mod E)(a) = f(a * gamma_s), gamma_s = c^((H^s - 1)/M), for random binary
    f, all a, by polynomial arithmetic modulo E over GF(16) (M = 15, H = 16) and GF(32) (M = 31, H = 32).
J3  The recognizer as described (window fits, backward extension and vote, refit, distance test,
    minimal recurrence, trace-bit root finding, candidate parameters, prefix membership) against
    true membership in W:
    (a) exhaustive, R = 12, one base over GF(16), w = 4, t = 0 (all 4,096 tapes);
    (b) exhaustive, R = 16, two bases over GF(16), w = 8, t = 0 (all 65,536 tapes);
    (c) sampled, R = 30, one base over GF(32), w = 5, t = 1: centres with 0, 1 and 2 errors and
        random tapes.
J4  Block generation: next block = low_w(high_w(F * block) * (1/F mod X^w)) equals direct stepping.
J5  Size arithmetic: (m+1) l - d against sqrt(d log R), and 2w(2t+1) <= R, at the stated regime."""
import itertools, random, sys
from math import log2, ceil, sqrt, comb
sys.path.insert(0, ".")
from lemma_core import GF, reduce_basis, in_span
random.seed(184)
par = lambda x: bin(x).count("1") & 1

print("J1")
for (r, l) in ((4, 4), (5, 5), (4, 8), (6, 12), (10, 40), (20, 2000)):
    M = 2 ** r - 1; Q = 2 ** l; assert (Q - 1) % M == 0
    if M <= 1100000 and l <= 40:
        b = 1; s = 1
        while s % M: s = (s * Q + 1) % M; b += 1                # s = 1 + Q + ... + Q^(b-1) mod M
        assert b == M
    else: assert Q % M == 1                                     # then the sum is b modulo M, so the least b is M
print("  (r, l) = (4,4), (5,5), (4,8), (6,12), (10,40): the least b with M | 1 + Q + ... + Q^(b-1) is M; for (20, 2000): Q = 1 mod M, so the sum is b mod M")

def field(l):
    F = GF(l); q = 1 << l
    c = next(g for g in range(2, q) if len({F.pw(g, e) for e in range(q - 1)}) == q - 1) if l <= 5 else None
    return F, q, c
def polmulmod(F, a, b, M, c):                                    # modulo Z^M - c
    out = [0] * M
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    k = i + j; v = F.mul(x, y)
                    if k >= M: k -= M; v = F.mul(v, c)
                    out[k] ^= v
    return out
print("J2")
for l in (4, 5):
    F, q, c = field(l); M = q - 1; H = q
    assert all(F.pw(x, M) != c for x in range(q))               # no root
    Zp = [0, 1] + [0] * (M - 2); cur = Zp; first = None
    for b in range(1, M + 1):
        nxt = [1] + [0] * (M - 1); base = cur; e = q
        while e:                                                 # cur^q by square and multiply
            if e & 1: nxt = polmulmod(F, nxt, base, M, c)
            base = polmulmod(F, base, base, M, c); e >>= 1
        cur = nxt
        if cur == Zp and first is None: first = b
    assert first == M
    gam = [F.pw(c, ((H ** s - 1) // M) % (q - 1)) for s in range(3)]
    cnt = 0
    for trial in range(8):
        f = [random.randrange(2) for _ in range(M)]
        for s in range(3):
            g = f
            for _ in range(s):                                   # g := g^H modulo E
                acc = [1] + [0] * (M - 1); base = g; e = H
                while e:
                    if e & 1: acc = polmulmod(F, acc, base, M, c)
                    base = polmulmod(F, base, base, M, c); e >>= 1
                g = acc
            for a in range(q):
                ev = lambda pol, x: __import__("functools").reduce(lambda acc2, co: F.mul(acc2, x) ^ co, reversed(pol), 0)
                assert ev(g, a) == ev(f, F.mul(a, gam[s])); cnt += 1
    print(f"  GF({q}), M = {M}: Z^M - c has no root and Z^(Q^b) = Z first at b = M (irreducible); (f^(H^s) mod E)(a) = f(a gamma_s) in {cnt} cases (s = 0, 1, 2)")

# ---------- the recognizer ----------
def solve_f2(rows, rhs, nvar):
    """one solution of rows . g = rhs over F_2 (rows as bitmasks), or None"""
    aug = [(r, b) for r, b in zip(rows, rhs)]; piv = {}
    for r, b in aug:
        for col, (pr, pb) in piv.items():
            if (r >> col) & 1: r ^= pr; b ^= pb
        if r:
            col = r.bit_length() - 1
            for c2 in list(piv):
                pr, pb = piv[c2]
                if (pr >> col) & 1: piv[c2] = (pr ^ r, pb ^ b)
            piv[col] = (r, b)
        elif b: return None
    g = 0
    for col, (pr, pb) in piv.items():
        if pb: g |= 1 << col
    return g
def fit(bits, w):
    """G = 1 + g_1 X + ... + g_(w-1) X^(w-1) + X^w with sum_k G_k u_(i+k) = 0 for i < w on a window of 2w bits; fallback X^w + 1"""
    rows = []; rhs = []
    for i in range(w):
        rows.append(sum(bits[i + k] << (k - 1) for k in range(1, w))); rhs.append(bits[i] ^ bits[i + w])
    g = solve_f2(rows, rhs, w - 1)
    if g is None: g = 0
    return [1] + [(g >> (k - 1)) & 1 for k in range(1, w)] + [1]
def extend_back(G, w, bits, count):                              # bits: w known bits at positions p..p+w-1; returns `count` earlier bits
    seq = list(bits)
    for _ in range(count): seq.insert(0, sum(G[k] & seq[k - 1] for k in range(1, w + 1)) & 1)
    return seq[:count]
def generate(G, w, start, R):
    seq = list(start)
    while len(seq) < R: seq.append(sum(G[k] & seq[len(seq) - w + k] for k in range(w)) & 1)
    return seq[:R]
class Setup:
    def __init__(self, l, m, R, t):
        self.F, self.q, self.c = field(l); self.l, self.m, self.R, self.t = l, m, R, t; self.w = m * l
        M = self.q - 1; H = self.q; F = self.F
        self.gam = [F.pw(self.c, ((H ** s - 1) // M) % (self.q - 1)) for s in range(m)]
        self.Ua = {}
        for a in range(1, self.q):
            vecs = []
            for s in range(m):
                base = F.mul(a, self.gam[s]); pw = [1]
                for i in range(1, R): pw.append(F.mul(pw[-1], base))
                for bit in range(l): vecs.append(sum(((pw[i] >> bit) & 1) << i for i in range(R)))
            self.Ua[a] = reduce_basis(vecs)
        self.centres = set()
        for a, basis in self.Ua.items():
            pts = {0}
            for b in basis: pts |= {x ^ b for x in pts}
            self.centres |= pts
        self.centres |= {0, 1}                                   # the zero parameter: only the first bit may be nonzero
        self.pref = {a: reduce_basis([b & ((1 << (2 * self.w)) - 1) for b in basis]) for a, basis in self.Ua.items()}
    def truth(self, x):
        t = self.t
        if t == 0: return x in self.centres
        return any(bin(x ^ u).count("1") <= t for u in self.centres)
    # polynomial arithmetic over GF(q) modulo a monic P (list of coefficients, low first)
    def pmod_mul(self, a, b, P):
        F = self.F; d = len(P) - 1; out = [0] * (2 * d)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y: out[i + j] ^= F.mul(x, y)
        for i in range(2 * d - 1, d - 1, -1):
            cf = out[i]
            if cf:
                for k in range(d + 1): out[i - d + k] ^= F.mul(cf, P[k])
        return out[:d]
    def recognise(self, x):
        R, w, t, F, l = self.R, self.w, self.t, self.F, self.l
        if bin(x).count("1") <= t or bin(x ^ 1).count("1") <= t: return True        # zero parameter and the zero sequence
        xb = [(x >> i) & 1 for i in range(R)]; votes = [0] * (2 * w)
        for win in range(2 * t + 1):
            p = win * 2 * w; G = fit(xb[p:p + 2 * w], w)
            pre = xb[:2 * w] if p == 0 else (extend_back(G, w, xb[p:p + w], p))[:2 * w]
            for i in range(2 * w): votes[i] += pre[i]
        prefix = [1 if 2 * v > 2 * t + 1 else 0 for v in votes]
        G = fit(prefix, w); v = generate(G, w, prefix[:w], R)
        if sum(a ^ b for a, b in zip(v, xb)) > t: return False
        if not any(v): return True
        vi = sum(b << i for i, b in enumerate(v))
        # minimal recurrence: first dependence among the length-w columns starting at positions 0..w
        cols = [sum(v[p + i] << i for i in range(w)) for p in range(w + 1)]; basis = []; P = None
        for e, colv in enumerate(cols):
            tag = 1 << e; cur = colv
            for bv, bt in basis:
                if cur ^ bv < cur: cur ^= bv; tag ^= bt
            if cur == 0: P = [(tag >> k) & 1 for k in range(e + 1)]; break
            basis.append((cur, tag)); basis.sort(reverse=True)
        if P is None or len(P) < 2: return False
        d = len(P) - 1
        # trace-bit root finding in GF(q)[X]/P
        vq = [1] + [0] * (d - 1); bitsrec = []
        Xp = ([0, 1] + [0] * (d - 2)) if d >= 2 else [P[0]]      # X modulo P (for degree 1, X = P_0)
        for bi in range(l):
            b = 1 << bi; term = [F.mul(b, co) for co in Xp]; T = [0] * d
            for i in range(l):
                T = [a2 ^ b2 for a2, b2 in zip(T, term)]; term = self.pmod_mul(term, term, P)
            prod = self.pmod_mul(vq, T, P)
            if any(prod): vq = prod; bitsrec.append(1)
            else: bitsrec.append(0)
        def tr(z):
            acc = 0; y = z
            for _ in range(l): acc ^= y; y = F.mul(y, y)
            return acc & 1 if acc in (0, 1) else None
        roots = [rho for rho in range(self.q) if all(tr(F.mul(1 << bi, rho)) == bitsrec[bi] for bi in range(l))]
        cands = set()
        for rho in roots:
            y = rho
            for _ in range(l):
                for s in range(self.m):
                    a = F.mul(y, F.inv(self.gam[s]))
                    if a: cands.add(a)
                y = F.mul(y, y)
        pm = vi & ((1 << (2 * w)) - 1)
        return any(in_span(self.pref[a], pm) for a in cands)

print("J3")
S = Setup(4, 1, 12, 0); bad = [x for x in range(1 << 12) if S.recognise(x) != S.truth(x)]
print(f"  (a) R = 12, GF(16), one base, w = 4, t = 0: |W| = {sum(S.truth(x) for x in range(1 << 12))}; recognizer and true membership disagree on {len(bad)} of 4096 tapes")
badA = bad
S = Setup(4, 2, 16, 0); bad = []; cntW = 0
for x in range(1 << 16):
    tv = S.truth(x); cntW += tv
    if S.recognise(x) != tv: bad.append(x)
print(f"  (b) R = 16, GF(16), two bases, w = 8, t = 0: |W| = {cntW}; disagreements on {len(bad)} of 65536 tapes")
badB = bad
S = Setup(5, 1, 30, 1); cl = sorted(S.centres); res = {0: [0, 0], 1: [0, 0], 2: [0, 0], "random": [0, 0]}; bad = 0
for trial in range(6000):
    kind = (0, 1, 2, "random")[trial % 4]
    if kind == "random": x = random.getrandbits(30)
    else:
        x = random.choice(cl)
        for i in random.sample(range(30), kind): x ^= 1 << i
    tv = S.truth(x); rv = S.recognise(x); res[kind][0] += tv; res[kind][1] += rv; bad += (tv != rv)
print(f"  (c) R = 30, GF(32), one base, w = 5, t = 1, {len(cl)} centres: (true members, accepted) for centres with 0, 1, 2 errors and random tapes: {res[0]}, {res[1]}, {res[2]}, {res['random']}; disagreements {bad} of 6000")
if badA or badB:
    print("  first disagreements:", [(hex(x), 'true member' if Setup(4, 1, 12, 0).truth(x) else 'not a member') for x in badA[:5]], [hex(x) for x in badB[:5]])

print("J4")
cnt = 0
for trial in range(200):
    w = random.randint(2, 10); G = [1] + [random.randrange(2) for _ in range(w - 1)] + [1]; start = [random.randrange(2) for _ in range(w)]
    seq = generate(G, w, start, 4 * w); Fp = G[::-1]                 # feedback polynomial with constant term 1
    inv = [1] + [0] * (w - 1)
    for i in range(1, w): inv[i] = sum(Fp[k] & inv[i - k] for k in range(1, i + 1)) & 1
    block = seq[:w]
    for blk in range(1, 4):
        prod = [0] * (2 * w + 1)
        for i in range(w + 1):
            if Fp[i]:
                for j2 in range(w):
                    if block[j2]: prod[i + j2] ^= 1
        high = prod[w:2 * w]; nxt = [sum(high[k] & inv[i - k] for k in range(i + 1)) & 1 for i in range(w)]
        assert nxt == seq[blk * w:(blk + 1) * w]; block = nxt
    cnt += 1
print(f"  {cnt} random reversible recurrences (order 2 to 10): block-wise generation equals direct stepping")

print("J5")
for (lgn, a, g) in ((10, 15, 2), (20, 15, 2), (20, 22, 3)):
    n = 2 ** lgn; R = n ** a; k = n ** g; d = k - ceil(k ** 0.75); t = n // lgn
    r = ceil(log2(R + 1)); M = 2 ** r - 1; j = r * ceil(sqrt(d / r)); m = ceil(d / j); l = j + 3 * r; w = m * l
    over = (m + 1) * l - d; logb = t * log2(R / t) + t * 1.45
    assert 2 ** (3 * r) >= 4 * M * m and 2 * w * (2 * t + 1) <= R
    print(f"  n = 2^{lgn}, a = {a}, g = {g}: (m+1) l - d = {over:.3e} = {over / sqrt(d * r):.2f} sqrt(d r); log2 b(R,t) ~ {logb:.3e}; k - d = {k - d:.3e} (covers both: {k - d >= over + logb}); "
          f"2w(2t+1)/R = {2 * w * (2 * t + 1) / R:.1e}; k^6/(R k) = {k ** 5 / R:.1e}")
