#!/usr/bin/env python3
"""Self-contained. python3 -I qdensity.py nmin nmax [bases]. For K = GF(2^n) and F2-bases B (random, plus the
polynomial basis), Q_B = set of projective points [X : Y : beta_B(X, Y)], (X, Y) != 0, i.e. the K-lines that
meet S_B = {(X, Y, beta_B(X, Y))} off 0. Prints |Q_B| / (q^2 + q + 1) (the probability that a uniformly random
K-line meets a uniformly random K3 image off 0) and the mean number of points of S_B per K-line it meets."""
import sys, random
import numpy as np

POLY = {2: 0x7, 3: 0xb, 4: 0x13, 5: 0x25, 6: 0x43, 7: 0x83, 8: 0x11d, 9: 0x211, 10: 0x409}


def field(n):
    q = 1 << n; P = POLY[n]
    exp = np.zeros(2 * q, dtype=np.int64); v = 1
    for i in range(q - 1):
        exp[i] = v; v <<= 1
        if v & q: v ^= P
    exp[q - 1:2 * q - 2] = exp[:q - 1]
    log = np.zeros(q, dtype=np.int64); log[exp[:q - 1]] = np.arange(q - 1)
    return exp, log


def rank(vs):
    piv = {}
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)


def qdens(n, cols, exp, log):
    q = 1 << n; x = np.arange(q)
    Bt = np.zeros(q, dtype=np.int64)
    for i in range(n): Bt ^= np.where((x >> i) & 1, cols[i], 0)
    Bi = np.zeros(q, dtype=np.int64); Bi[Bt] = x
    X = np.repeat(x, q); Y = np.tile(x, q); keep = (X | Y) != 0; X, Y = X[keep], Y[keep]
    Z = Bt[Bi[X] & Bi[Y]]
    # normalise projective point: divide by first nonzero coordinate (X, then Y)
    lead = np.where(X != 0, X, Y); inv = exp[(q - 1 - log[lead]) % (q - 1)]
    def m(a, b):
        return np.where((a == 0) | (b == 0), 0, exp[log[np.maximum(a, 1)] + log[np.maximum(b, 1)]])
    key = m(X, inv) | (m(Y, inv) << n) | (m(Z, inv) << (2 * n))
    u = np.unique(key)
    return len(u) / (q * q + q + 1), len(X) / len(u)


if __name__ == "__main__":
    nmin, nmax = int(sys.argv[1]), int(sys.argv[2]); nb = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    rng = random.Random(4)
    for n in range(nmin, nmax + 1):
        exp, log = field(n); q = 1 << n; res = []
        bases = [[1 << i for i in range(n)]]
        while len(bases) < nb + 1:
            c = [rng.randrange(1, q) for _ in range(n)]
            if rank(c) == n: bases.append(c)
        for c in bases: res.append(qdens(n, c, exp, log))
        print("n=%d: poly basis rho=%.4f (pts/line %.3f); random bases rho=%s" % (
            n, res[0][0], res[0][1], " ".join("%.4f" % r[0] for r in res[1:])), flush=True)
