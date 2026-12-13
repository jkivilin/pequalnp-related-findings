#!/usr/bin/env python3
"""Side project 247: exact (E_P w)^2 / M_2(w) for a few product weights w (by Hamming weight) on the
symmetric 2x2 GF(2) ensemble; M_2 = max over all 4194303 nonempty RM(2,6) supports, integer arithmetic."""
from fractions import Fraction
import numpy as np

RANK = [0, 1, 1, 2, 1, 2, 2, 2]
gens = []
for m in range(64):
    if bin(m).count("1") <= 2:
        gens.append(sum(1 << p for p in range(64) if p & m == m))
tts = np.zeros(1, dtype=np.uint64)
for g in gens:
    tts = np.concatenate([tts, tts ^ np.uint64(g)])
tts = tts[1:]
bidx = [((tts >> np.uint64(8 * j)) & np.uint64(255)).astype(np.uint8) for j in range(8)]
POP8 = np.array([bin(i).count("1") for i in range(256)], dtype=np.int64)
cnt = sum(POP8[b] for b in bidx)


def M2(Wint):
    s = np.zeros(len(tts), dtype=np.int64)
    for j in range(8):
        t = np.zeros(256, dtype=np.int64)
        for k in range(8):
            t[((np.arange(256) >> k) & 1) == 1] += Wint[8 * j + k]
        s += t[bidx[j]]
    best = Fraction(0)
    for c in np.unique(cnt):
        sel = cnt == c
        best = max(best, Fraction(int(s[sel].max()), int(c)))
    return best


for name, hw in [("n=1 dual (0,1/2,1,1/2)", (0, Fraction(1, 2), 1, Fraction(1, 2))),
                 ("(0,71/100,1,71/100)", (0, Fraction(71, 100), 1, Fraction(71, 100))),
                 ("(0,.7064,1,.7072)", (0, Fraction(7064, 10000), 1, Fraction(7072, 10000))),
                 ("hub (0,7/20,1,3/4)", (0, Fraction(7, 20), 1, Fraction(3, 4)))]:
    w = [Fraction(hw[bin(v).count("1")]) for v in range(8)]
    den = 1
    for x in w:
        den = den * x.denominator // np.gcd(den, x.denominator)
    wi = np.array([int(x * den) for x in w], dtype=np.int64)
    W = np.outer(wi, wi).T.reshape(-1)
    m2 = M2(W) / den ** 2
    epw = sum(Fraction(RANK[v], 11) * w[v] for v in range(8))
    val = epw ** 2 / m2
    print(f"{name}: E_P w = {epw}, M_2(w) = {m2}, (E_P w)^2/M_2 = {val} = {float(val):.10f}, "
          f"E_P w / M_2^(1/2) = {float(val) ** .5:.10f}")
