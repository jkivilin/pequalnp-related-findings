#!/usr/bin/env python3
"""Self-contained driver (python3 -I rt.py n...). Needs bin/rt (rt.c here).
R(t) = sum over u in F2^n with u & M_t u = 0 of 2^(-|u| - |M_t u|) for all t in K = GF(2^n), M_t the matrix of
multiplication by t in a basis B (bases: polynomial, type-I normal if any, two random). |S meet {A2 = t A3}| = 2^n R(t).
Checks: exact sum rule sum_{t != 0} (R(t) - 1) = 2^n - 2 (3/2)^n + 1; R(0) = (3/2)^n; R(1) = 1;
for n <= 12 the dual formula R(t) = sum over lam of [g(lam) & g(lam t) = 0] 2^(-|g(lam)| - |g(lam t)|),
g(e) = (Tr(e b_k))_k (multiplication in the trace-dual basis is M_t^T)."""
import sys, os, random, subprocess, time
from fractions import Fraction
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
POLY = {4: 0x13, 5: 0x25, 6: 0x43, 7: 0x83, 8: 0x11d, 9: 0x211, 10: 0x409, 11: 0x805, 12: 0x1053, 13: 0x201b,
        14: 0x4443, 15: 0x8003, 16: 0x1100b, 17: 0x20009, 18: 0x40081, 20: 0x100009}
TMP = os.path.join(HERE, "tmp"); os.makedirs(TMP, exist_ok=True)
def field(n):
    q = 1 << n; N = q - 1; exp = [0] * (2 * N); v = 1
    for i in range(N):
        exp[i] = v; v <<= 1
        if v & q: v ^= POLY[n]
    assert v == 1 and len(set(exp[:N])) == N
    exp[N:] = exp[:N]; log = [0] * q
    for i in range(N): log[exp[i]] = i
    return q, N, exp, log
def rank(vs):
    piv = {}
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)
def bases(n, exp, N, rng):
    q = 1 << n; out = [("polynomial", [exp[i] for i in range(n)])]
    p = n + 1
    if all(p % d for d in range(2, p)) and len({pow(2, i, p) for i in range(n)}) == n:
        out.append(("normal-I", [exp[(N // p * k) % N] for k in range(1, n + 1)]))
    for r in range(2):
        while True:
            b = [rng.randrange(1, q) for _ in range(n)]
            if rank(b) == n: out.append(("random%d" % r, b)); break
    return out
def run(n, B, tag):
    bf = os.path.join(TMP, "basis_%s.txt" % tag)
    with open(bf, "w") as f: f.write("\n".join("%x" % b for b in B) + "\n")
    out = subprocess.run([os.path.join(HERE, "bin", "rt"), str(n), hex(POLY[n]), bf], check=True, capture_output=True, text=True).stdout
    a = np.array([[int(x) for x in l.split()] for l in out.split("\n") if l.strip()], dtype=object)
    return a
def dual_check(n, q, N, exp, log, B, S):
    ex = np.array(exp, dtype=np.int64); lg = np.array(log, dtype=np.int64)
    tr = np.zeros(q, dtype=np.int64)
    for e in range(1, q):
        t = 0; x = e
        for _ in range(n): t ^= x; x = exp[2 * log[x] % N] if x else 0
        tr[e] = t
    g = np.zeros(q, dtype=np.int64)
    for k, b in enumerate(B):
        pr = np.zeros(q, dtype=np.int64); pr[1:] = ex[(lg[1:] + log[b]) % N]; g |= tr[pr] << k
    pc = np.array([bin(i).count("1") for i in range(q)], dtype=np.int64)
    lam = np.arange(q)
    ok = True
    for t in range(q):
        lt = np.zeros(q, dtype=np.int64)
        if t: lt[1:] = ex[(lg[1:] + log[t]) % N]
        a, b = g[lam], g[lt]
        val = np.where((a & b) == 0, np.left_shift(1, 2 * n - pc[a] - pc[b]), 0).sum()
        ok &= int(val) == int(S[t])
    return ok
rng = random.Random(3210)
for n in [int(a) for a in sys.argv[1:]]:
    q, N, exp, log = field(n); F4 = 4**n
    for name, B in bases(n, exp, N, rng):
        t0 = time.time(); a = run(n, B, "%d_%s" % (n, name)); dt = time.time() - t0
        S = a[:, 1]; LB = a[:, 2]
        assert S[0] == 6**n and S[1] == F4
        lhs = sum(int(S[t]) for t in range(1, q)) - (q - 1) * F4
        assert lhs == F4 * (q + 1) - 2 * 6**n, "sum rule failed"
        chk = dual_check(n, q, N, exp, log, B, S) if n <= 12 else None
        R = np.array([float(Fraction(int(s), F4)) for s in S])
        Rn = R.copy(); Rn[0] = 0; Rn[1] = 0
        print("== n=%d basis=%s (%.1f s): sum rule OK; R(0) = (3/2)^n = %.2f, R(1) = 1; dual formula check: %s"
              % (n, name, dt, 1.5**n, {True: "OK", False: "FAIL", None: "skipped"}[chk]))
        assert chk in (True, None)
        thr = [(2, "2"), (4, "4"), (8, "8"), (16, "16"), (n, "n"), (n * n, "n^2")]
        print("   #t (t != 0, 1) with R(t) >= T:", ", ".join("T=%s: %d" % (tn, int((Rn >= T).sum())) for T, tn in thr))
        print("   mass sum_{t != 0, 1: R(t) >= T} R(t) / 2^n:", ", ".join("T=%s: %.4f" % (tn, float(Rn[Rn >= T].sum()) / q) for T, tn in thr))
        M2 = sum(int(S[t]) ** 2 for t in range(1, q))
        print("   M2 = sum_{t != 0} R(t)^2 = %.4f * 2^n (exact numerator / 16^n / 2^n)" % float(Fraction(M2, 16**n * q)))
        print("   sum over t != 0 of R(t)^2 = %.3f ; second moment / q = %.4f ; max over t != 0,1 of R = %.3f"
              % (float((R[1:] ** 2).sum()), float((R[1:] ** 2).sum() / q), float(Rn.max())))
        top = np.argsort(-Rn, kind="stable")[:12]
        print("   top t: " + "; ".join("x^%d R=%.3f LB=%.3f units=%d dist=%d w2=%d minw=%d" % (log[t], R[t], float(Fraction(int(LB[t]), F4)), a[t, 3], a[t, 4], a[t, 5], a[t, 6]) for t in top))
        un = np.array([int(x) for x in a[:, 3]])
        for T in (2, 4, 8):
            sel = Rn >= T
            if sel.any():
                print("   R >= %d: min units %d, mean units %.2f, mean LB/R %.3f" % (T, int(un[sel].min()), float(un[sel].mean()),
                      float(np.mean([float(Fraction(int(LB[t]), int(S[t]))) for t in np.nonzero(sel)[0]]))))
        sys.stdout.flush()
