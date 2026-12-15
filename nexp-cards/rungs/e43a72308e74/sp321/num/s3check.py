#!/usr/bin/env python3
"""Self-contained (python3 -I s3check.py [nmax]). Exhaustive exact checks of the S3a/S3b lemmas (NOTES.md, L1-L6),
aligned image S = {(A1, A2, A3) : A_j = e(I_j), I_1, I_2, I_3 pairwise disjoint} in letter-line coordinates,
e(I) = sum of b_k over k in I, for every t, n = 3..nmax (default 6), bases: polynomial, type-I normal (n = 4),
two random. All arithmetic exact (Fraction).
L1  |S meet {A2 = t A3}| = 2^n R(t) for all t (direct count over the 4^n points).
L2  R(0) = (3/2)^n, R(1) = 1, sum_{t != 0} (R(t) - 1) = 2^n - 2 (3/2)^n + 1.
L3  M2 = sum_{t != 0} R(t)^2 = 3 2^n + 1 - 4 (3/2)^n + sum_{c != 0} Q(c), Q(1) = (3/2)^n - 2 (5/4)^n + 1.
L4  sum_{t != 0} L(t) = 3^n - 2^n and sum_{t != 0} L(t)^2 = 2 3^n - 3 2^n + 1 + sum over the points p of S in the
    plane A3 = 0 with A1, A2 != 0 of N_S(p)  (N_S counted directly).
L5  for t != 0, 1 with unit-column set U and sigma (t b_k = b_sigma(k)): R(t) >= Z(t) := sum over I in U with
    I meet sigma(I) empty of 4^-|I|  >= 1.2^|U|, and Z(t) = (5/4)^|U| when sigma(U) meets U nowhere.
L6  sum over t != 0, 1 of |U(t)| = n (n - 1).
L9  for every w: sum_{t != 0} (R_<=w(t) - 1) = sum_{2 <= j <= w} C(n, j) (2^j - 2) 2^-j  (R_<=w: pairs of total weight <= w)."""
import sys, random, itertools
from fractions import Fraction as Fr
POLY = {3: 0xb, 4: 0x13, 5: 0x25, 6: 0x43, 7: 0x83}
def field(n):
    q = 1 << n; N = q - 1; exp = [0] * (2 * N); v = 1
    for i in range(N):
        exp[i] = v; v <<= 1
        if v & q: v ^= POLY[n]
    assert v == 1
    exp[N:] = exp[:N]; log = [0] * q
    for i in range(N): log[exp[i]] = i
    mul = lambda a, b: exp[log[a] + log[b]] if (a and b) else 0
    return q, N, exp, log, mul
def rank(vs):
    piv = {}
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)
pc = lambda x: bin(x).count("1")
def check(n, B, name):
    q, N, exp, log, mul = field(n)
    elt = [0] * q
    for c in range(1, q):
        low = c & -c; elt[c] = elt[c ^ low] ^ B[low.bit_length() - 1]
    crd = [0] * q
    for c in range(q): crd[elt[c]] = c
    assert sorted(elt) == list(range(q))
    M = lambda t, u: crd[mul(t, elt[u])]                      # M_t u
    R = {}; Lc = {}
    for t in range(q):
        R[t] = sum((Fr(1, 2 ** (pc(u) + pc(M(t, u)))) for u in range(q) if not (u & M(t, u))), Fr(0))
        Lc[t] = sum(1 for u in range(q) if not (u & M(t, u)))
    # L1: direct count of S meet {A2 = t A3}
    pts = [(elt[i1], elt[i2], elt[i3]) for i1 in range(q) for i2 in range(q) if not (i1 & i2)
           for i3 in range(q) if not (i3 & (i1 | i2))]
    assert len(pts) == 4 ** n
    for t in range(q):
        cnt = sum(1 for (a1, a2, a3) in pts if a2 == mul(t, a3))
        assert cnt == 2 ** n * R[t], ("L1", t)
    # L2
    assert R[0] == Fr(3, 2) ** n and R[1] == 1
    assert sum(R[t] - 1 for t in range(1, q)) == 2 ** n - 2 * Fr(3, 2) ** n + 1
    # L3
    M2 = sum(R[t] ** 2 for t in range(1, q))
    Q = {}
    for c in range(1, q):
        s = Fr(0)
        for u in range(1, q):
            Mu = M(c, u)
            for v in range(1, q):
                if u & v: continue
                Mv = M(c, v)
                if Mu & Mv: continue
                s += Fr(1, 2 ** (pc(u) + pc(v) + pc(Mu) + pc(Mv)))
        Q[c] = s
    assert Q[1] == Fr(3, 2) ** n - 2 * Fr(5, 4) ** n + 1
    assert M2 == 3 * 2 ** n + 1 - 4 * Fr(3, 2) ** n + sum(Q.values()), "L3"
    # L4
    assert sum(Lc[t] for t in range(1, q)) == 3 ** n - 2 ** n
    Sset = set(pts)
    Nsum = 0
    for (a1, a2, a3) in pts:
        if a3 == 0 and a1 and a2:
            Nsum += sum(1 for a in range(1, q) if (mul(a, a1), mul(a, a2), 0) in Sset)
    assert sum(Lc[t] ** 2 for t in range(1, q)) == 2 * 3 ** n - 3 * 2 ** n + 1 + Nsum, "L4"
    # L5, L6
    totU = 0; worst = None
    for t in range(2, q):
        cols = [M(t, 1 << k) for k in range(n)]
        U = [k for k in range(n) if pc(cols[k]) == 1]
        sig = {k: cols[k].bit_length() - 1 for k in U}
        totU += len(U)
        Z = Fr(0)
        for r in range(len(U) + 1):
            for I in itertools.combinations(U, r):
                if not set(I) & {sig[k] for k in I}: Z += Fr(1, 4 ** r)
        assert R[t] >= Z >= Fr(6, 5) ** len(U), ("L5", t)
        if not set(U) & set(sig.values()): assert Z == Fr(5, 4) ** len(U)
        r = R[t] / Z
        if worst is None or r < worst: worst = r
    assert totU == n * (n - 1), "L6"
    from math import comb
    for w in range(0, 2 * n + 1):
        lhs = sum(sum((Fr(1, 2 ** (pc(u) + pc(M(t, u)))) for u in range(q) if not (u & M(t, u)) and pc(u) + pc(M(t, u)) <= w), Fr(0)) - 1 for t in range(1, q))
        assert lhs == sum(Fr(comb(n, j) * (2 ** j - 2), 2 ** j) for j in range(2, min(w, n) + 1)), ("L9", w)
    print("n=%d basis=%-10s: L1-L6, L9 pass for all %d t; M2/2^n = %.4f, sum_c Q(c)/2^n = %.4f, max_{t!=0,1} R = %.3f"
          % (n, name, q, float(M2 / 2 ** n), float(sum(Q.values()) / 2 ** n), float(max(R[t] for t in range(2, q)))), flush=True)
rng = random.Random(6)
nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
for n in range(3, nmax + 1):
    q, N, exp, log, mul = field(n)
    bases = [("polynomial", [exp[i] for i in range(n)])]
    p = n + 1
    if all(p % d for d in range(2, p)) and len({pow(2, i, p) for i in range(n)}) == n:
        bases.append(("normal-I", [exp[(N // p * k) % N] for k in range(1, n + 1)]))
    for r in range(2):
        while True:
            b = [rng.randrange(1, q) for _ in range(n)]
            if rank(b) == n: bases.append(("random%d" % r, b)); break
    for name, B in bases: check(n, B, name)
print("ALL PASS")
