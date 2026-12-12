#!/usr/bin/env python3
"""Project 177: parameter arithmetic for the comparison with Tell and Chen-Tell.

P1  Tell Thm 5.1: wires n^(1+eps), exceptional inputs 2^(n^(1-delta)) / 10, delta = d * 30^(d-1) * eps.
    With eps = 2^(-10d) (Thm 1.1): delta < 1/(5d) for every d.
P2  With eps = c^(-d): delta = (d/30) * (30/c)^d (Chen-Tell's restatement); delta < 1 for all
    large d needs c > 30.  The bootstrapping hypothesis (Chen-Tell Thm 4) needs c < phi.
P3  The reduction's test circuit (20341982): k batches of 128 n r^2 independent suffixes of an
    r-bit verifier of size s, one threshold comparison on top.  Width W, wires, wire exponent,
    and the exponent of the exceptional set, log2 B = W - n, against Tell's W^(1-delta)."""
from fractions import Fraction as Fr
from math import log, sqrt
print("P1")
for d in range(1, 41):
    eps = Fr(1, 2 ** (10 * d)); delta = d * Fr(30) ** (d - 1) * eps
    assert delta < Fr(1, 5 * d)
print("  d = 1..40: delta = d*30^(d-1)*2^(-10d) < 1/(5d); e.g. d = 3: delta = %.2e, wires n^(1+%.1e)" % (float(3 * 900 * Fr(1, 2 ** 30)), 2.0 ** -30))
print("P2")
phi = (1 + sqrt(5)) / 2
for c in (1.61, 2, 10, 30, 31, 60):
    ds = [d for d in range(1, 400) if log(d / 30) + d * log(30 / c) < 0]
    reg = "no depth" if not ds else (f"all d >= {ds[0]}" if ds[-1] == 399 and ds == list(range(ds[0], 400)) else f"only d in {ds[0]}..{ds[-1]}" if ds == list(range(ds[0], ds[-1] + 1)) else "scattered")
    print(f"  c = {c}: delta = (d/30)(30/c)^d < 1 for {reg}; inside the bootstrapping hypothesis (c < phi = {phi:.3f}): {c < phi}")
print("  at depth d the known algorithm has wire exponent 1 + c^(-d) with c > 30; the hypothesis needs c < phi:")
for d in (2, 3, 5, 10):
    print(f"    d = {d}: known < 1 + {30.0 ** -d:.2e}; needed 1 + {1.61 ** -d:.2e}; ratio of the excess exponents {(30 / 1.61) ** d:.2e}")
print("P3")
for (lgn, dexp, e) in ((20, 2, 1), (20, 2, 4), (40, 3, 2)):
    n = 2 ** lgn; r = n ** dexp; s = n ** dexp; k = n ** e           # verifier padded so that r = s
    T = 128 * n * r * r; W = k * T * r; wires = k * T * s + 2 * k * T
    wexp = log(wires) / log(W)
    have = W - n                                                      # log2 of the exceptional set at density 2^(-n)
    for d in (2, 3):
        delta = d * 30 ** (d - 1) * 2.0 ** (-10 * d)
        need = W ** (1 - delta)
        print(f"  n = 2^{lgn}, r = s = n^{dexp}, k = n^{e}: W = 2^{log(W, 2):.0f}, wire exponent {wexp:.4f}; "
              f"log2 B: have W - n = W(1 - 2^-{log(W / n, 2):.0f}), Tell depth {d} allows W^(1-delta) = W * 2^-{log(W, 2) * delta:.3f}")
