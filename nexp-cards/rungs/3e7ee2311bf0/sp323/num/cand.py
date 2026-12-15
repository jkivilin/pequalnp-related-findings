#!/usr/bin/env python3
"""Self-contained. python3 -I cand.py n KIND [param] [seed] OUTFILE: write candidate set H as raw uint32 points
(packed X | Y << n | Z << 2n, K = GF(2^n) in the polynomial basis, same polynomials as climb.c).
KIND: conic d       union of K-lines through (1, t, t^2), t in span(1, a, ..., a^(d-1)) (a = class of x)
      conicarc k    union of K-lines through (1, t, t^2), t in {0, 1, a, ..., a^(k-2)} (an arc of k points)
      subplane m    union of K-lines through the points of PG(2, GF(2^m)), m | n
      randlines k   union of K-lines through k random projective points (seeded)
      three d       union of three random F2-subspaces of dimension d (seeded)
      affplane      the affine K-plane {(1, s, t)}
      random s      s uniformly random nonzero points (seeded)
Prints |H| (nonzero points)."""
import sys, random
import numpy as np

POLY = {2: 0x7, 3: 0xb, 4: 0x13, 5: 0x25, 6: 0x43, 7: 0x83, 8: 0x11d, 9: 0x211, 10: 0x409}


def field(n):
    q = 1 << n; P = POLY[n]
    exp = np.zeros(2 * q, dtype=np.int64); v = 1
    for i in range(q - 1):
        exp[i] = v; v <<= 1
        if v & q: v ^= P
    assert v == 1, "polynomial not primitive"
    exp[q - 1:2 * q - 2] = exp[:q - 1]
    log = np.zeros(q, dtype=np.int64); log[exp[:q - 1]] = np.arange(q - 1)
    return exp, log


def mul_all(lam, t, exp, log, q):
    """lam (array of nonzero) times scalar t."""
    if t == 0: return np.zeros_like(lam)
    return exp[log[lam] + log[t]]


def klines(n, pts):
    q = 1 << n; exp, log = field(n); lam = np.arange(1, q); out = set()
    for (a, b, c) in pts:
        X = mul_all(lam, a, exp, log, q); Y = mul_all(lam, b, exp, log, q); Z = mul_all(lam, c, exp, log, q)
        out.update((X | (Y << n) | (Z << (2 * n))).tolist())
    out.discard(0); return out


def fmul(a, b, n):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> n: a ^= POLY[n]
    return r


def span(vecs):
    s = {0}
    for v in vecs:
        s |= {x ^ v for x in s}
    return s


def main():
    n = int(sys.argv[1]); kind = sys.argv[2]; args = sys.argv[3:]; out = args[-1]; args = args[:-1]
    q = 1 << n; rng = random.Random(int(args[1]) if len(args) > 1 else 7)
    if kind == "conic":
        d = int(args[0]); T0 = span([1 << i for i in range(d)])
        H = klines(n, [(1, t, fmul(t, t, n)) for t in T0])
    elif kind == "conicarc":
        k = int(args[0]); exp, _ = field(n); T0 = [0] + [int(exp[i]) for i in range(k - 1)]
        H = klines(n, [(1, t, fmul(t, t, n)) for t in T0])
    elif kind == "subplane":
        m = int(args[0]); assert n % m == 0
        sub = [x for x in range(q) if _pow(x, 1 << m, n) == x]
        assert len(sub) == 1 << m
        H = klines(n, [(a, b, c) for a in sub for b in sub for c in sub if a or b or c])
    elif kind == "randlines":
        k = int(args[0]); pts = set()
        while len(pts) < k:
            v = rng.randrange(1, 1 << (3 * n)); pts.add((v & (q - 1), (v >> n) & (q - 1), v >> (2 * n)))
        H = klines(n, list(pts))
    elif kind == "three":
        d = int(args[0]); H = set()
        for _ in range(3):
            H |= span([rng.randrange(1, 1 << (3 * n)) for _ in range(d)])
        H.discard(0)
    elif kind == "affplane":
        H = {1 | (s << n) | (t << (2 * n)) for s in range(q) for t in range(q)}
    elif kind == "random":
        s = int(args[0]); H = set()
        while len(H) < s: H.add(rng.randrange(1, 1 << (3 * n)))
    else:
        raise SystemExit("unknown kind")
    np.array(sorted(H), dtype="<u4").tofile(out)
    print("n=%d %s %s: |H| = %d" % (n, kind, " ".join(args), len(H)))


def _pow(x, e, n):
    r = 1
    while e:
        if e & 1: r = fmul(r, x, n)
        x = fmul(x, x, n); e >>= 1
    return r


if __name__ == "__main__":
    main()
