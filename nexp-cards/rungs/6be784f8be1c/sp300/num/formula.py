#!/usr/bin/env python3
"""The test of hub task 972ad8f4b09a at a given k, by exact O(q) counting (side project 300). numpy only.

K = GF(2^k), h = d = 1, s = x^2 + x, P = s^4 + s + 1, tr the absolute trace.
test(x, v): x not in {0,1} and (at least 3 of tr(v/x), tr((v+1)/x), tr(v/(x+1)), tr((v+1)/(x+1)) are 0, or
            tr(1/x) = tr(1/(x+1)) = 1 and P(x) != 0 and tr(s^i / P) = 0 for i = 0..3).
Hand derivation (PLAN.md): with t1 = tr(1/x), t2 = tr(1/(x+1)), N_ab = #{x not in {0,1} : (t1,t2) = (a,b)} and
E = #{exception points}:
   |S| = q (N00/4 + (N01 + N10)/2 + E);
   on the line v = c x, tr c = 0:  count = N01 + E + #{x not in {0,1} : t2 = 0, tr(c/(x+1)) = 0},
   which is N01 + E + q/4 - 1 - [k even] for c not in {0,1} and N01 + E + N00 + N10 for c in {0,1}.
The script computes N_ab and E exactly and prints the density and the line counts.
With --brute it also counts everything directly from the definition (O(q^2), small k only) and compares.
Usage: python3 -I formula.py KMIN KMAX [--brute]
"""
import sys, numpy as np
POLY = {8: 0x11D, 9: 0x211, 10: 0x409, 11: 0x805, 12: 0x1053, 13: 0x201B, 14: 0x4443, 15: 0x8003,
        16: 0x1100B, 17: 0x20009, 18: 0x40081, 19: 0x80027, 20: 0x100009, 21: 0x200005, 22: 0x400003,
        23: 0x800021, 24: 0x1000087}
def field(k):
    q = 1 << k; p = POLY[k]
    exp = np.zeros(2 * q, dtype=np.int64); log = np.zeros(q, dtype=np.int64)
    x = 1
    e = [0] * (q - 1)
    for i in range(q - 1):
        e[i] = x
        x <<= 1
        if x & q: x ^= p
    assert x == 1 and len(set(e)) == q - 1, "polynomial not primitive for k=%d" % k
    exp[:q - 1] = e; exp[q - 1:2 * q - 2] = e
    log[exp[:q - 1]] = np.arange(q - 1)
    return q, exp, log
def run(k, brute):
    q, exp, log = field(k)
    def mul(a, b):
        r = exp[log[a] + log[b]]
        return np.where((a == 0) | (b == 0), 0, r)
    def inv(a): return np.where(a == 0, 0, exp[(q - 1 - log[a]) % (q - 1)])
    X = np.arange(q, dtype=np.int64)
    # trace as a parity mask
    m = 0
    for i in range(k):
        y = 1 << i; t = 0
        for _ in range(k):
            t ^= y
            y = int(mul(np.int64(y), np.int64(y)))
        assert t in (0, 1)
        m |= t << i
    def tr(a):
        z = a & m
        for sh in (32, 16, 8, 4, 2, 1): z ^= z >> sh
        return z & 1
    t1 = tr(inv(X)); t2 = tr(inv(X ^ 1))
    s = mul(X, X) ^ X
    s2 = mul(s, s); s4 = mul(s2, s2); P = s4 ^ s ^ 1
    iP = inv(P)
    ex = (P != 0)
    spow = np.ones(q, dtype=np.int64)
    for i in range(4):
        ex &= (tr(mul(spow, iP)) == 0)
        spow = mul(spow, s)
    ok = (X > 1)
    N = {(a, b): int(np.sum(ok & (t1 == a) & (t2 == b))) for a in (0, 1) for b in (0, 1)}
    E = int(np.sum(ok & (t1 == 1) & (t2 == 1) & ex))
    S4 = q * (N[(0, 0)] + 2 * (N[(0, 1)] + N[(1, 0)]) + 4 * E)       # 4 |S|
    assert S4 % 4 == 0
    Ssize = S4 // 4
    generic = N[(0, 1)] + E + q // 4 - 1 - (1 if k % 2 == 0 else 0)
    special = N[(0, 1)] + E + N[(0, 0)] + N[(1, 0)]
    dens_ok = 3 * Ssize <= q * q
    line_ok = min(generic, special) > q // 2
    print(f"k={k} q={q}: N00={N[(0,0)]} N01={N[(0,1)]} N10={N[(1,0)]} N11={N[(1,1)]} E={E} (q/64={q/64:.1f}); "
          f"|S|={Ssize}, 3|S| <= q^2: {dens_ok} (ratio {Ssize/q/q:.5f}); line count {generic} for c not in "
          f"{{0,1}}, {special} for c in {{0,1}}; all lines > q/2={q//2}: {line_ok}; BOTH: {dens_ok and line_ok}",
          flush=True)
    if brute:
        tot = 0; least = q; lc = {}
        V = X
        ix = inv(X); ix1 = inv(X ^ 1)
        for x in range(2, q):
            a = tr(mul(V, ix[x])); b = tr(mul(V, ix1[x]))
            votes = (a == 0).astype(int) + ((a ^ t1[x]) == 0) + (b == 0) + ((b ^ t2[x]) == 0)
            row = (votes >= 3) | bool(t1[x] == 1 and t2[x] == 1 and ex[x])
            tot += int(row.sum())
        trc = tr(X)
        for c in range(q):
            if trc[c]: continue
            v = mul(np.full(q, c, dtype=np.int64), X)
            a = tr(mul(v, ix)); a1 = tr(mul(v ^ 1, ix)); b = tr(mul(v, ix1)); b1 = tr(mul(v ^ 1, ix1))
            votes = (a == 0).astype(int) + (a1 == 0) + (b == 0) + (b1 == 0)
            row = ok & ((votes >= 3) | ((t1 == 1) & (t2 == 1) & ex))
            lc[c] = int(row.sum())
        gen = {lc[c] for c in lc if c > 1}; spe = {lc[c] for c in lc if c <= 1}
        print(f"   brute force: |S|={tot} (formula {Ssize}: {tot == Ssize}); line counts for c not in {{0,1}}: "
              f"{sorted(gen)} (formula {generic}); for c in {{0,1}}: {sorted(spe)} (formula {special})", flush=True)
a = [t for t in sys.argv[1:] if not t.startswith("--")]
for k in range(int(a[0]), int(a[1]) + 1): run(k, "--brute" in sys.argv)
