"""analyze.py: class shares of Sigma = sum_{t != 0} (R(t) - 1)^2 (= sum_{c != 0} Q(c)) for the polynomial basis,
from lev.c outputs out/polyN.{bin,lev}.  Usage: python3 -I analyze.py N|name [...] (name = file prefix in out/, e.g. poly20_k5)"""
import sys
import numpy as np
from math import comb, floor

D = "/home/jussi/sources/pequalnp/side-project324_workdir/num/out/"

def run(name):
    lev = open(D + name + ".lev").read().split("\n")
    n = int(lev[0].split()[1])
    k = int(lev[0].split()[3])
    f = (1 << n) | (1 << k) | 1
    q = 1 << n
    dt = np.dtype([("S", "<u8"), ("wmin", "u1"), ("wt", "u1"), ("wi", "u1")])
    a = np.fromfile(D + name + ".bin", dtype=dt)
    R1 = a["S"][1:].astype(np.float64) / q          # R(t) - 1, t = 1..q-1
    wmin = a["wmin"][1:].astype(np.int64)
    wt = a["wt"][1:].astype(np.int64)
    wi = a["wi"][1:].astype(np.int64)
    Sig = float(np.sum(R1 * R1))
    M2 = float(np.sum((1 + R1) ** 2))
    out = []
    out.append("n=%d k=%d  M2/2^n=%.4f  Sigma/2^n=%.4f  identity M2=3q+1-4(3/2)^n+Sigma err=%.2e  sum rule err=%.2e"
               % (n, k, M2 / q, Sig / q, M2 - (3 * q + 1 - 4 * 1.5 ** n + Sig),
                  float(np.sum(R1)) - (q - 2 * 1.5 ** n + 1)))
    i = int(np.argmax(R1))
    out.append("  max R = %.3f at t=0x%x (|t|=%d, |1/t|=%d, wmin=%d); (5/4)^n = %.1f" % (R1[i] + 1, i + 1, wt[i], wi[i], wmin[i], 1.25 ** n))
    # powers of x
    def mul(u, v):
        r = 0
        for b in range(n):
            if (v >> b) & 1:
                r ^= u << b
        for b in range(2 * n - 2, n - 1, -1):
            if (r >> b) & 1:
                r ^= f << (b - n)
        return r
    px = set(); v = 1
    for j in range(1, n):
        v = mul(v, 2); px.add(v)
    # x^-j: inverse of x^j; x^(q-1) = 1 so x^-j = x^(q-1-j); generate by repeated multiplication of x^-1
    xinv = mul(1 ^ (1 << k), 0) if False else None
    # x^-1 = (x^(n-1) + x^(k-1)) since x (x^(n-1) + x^(k-1)) = x^n + x^k = 1
    xi = (1 << (n - 1)) | (1 << (k - 1)); v = 1
    for j in range(1, n):
        v = mul(v, xi); px.add(v)
    idx = np.array(sorted(px)) - 1
    sh = float(np.sum(R1[idx] ** 2)) / Sig
    out.append("  class x^(+-j), j<n: %d multipliers, share of Sigma %.4f" % (len(idx), sh))
    for kk in (1, 2, 3, 4):
        m = (wt <= kk) | (wi <= kk)
        out.append("  class |t|<=%d or |1/t|<=%d: %d multipliers, share %.4f" % (kk, kk, int(m.sum()), float(np.sum(R1[m] ** 2)) / Sig))
    out.append("  by wmin (min |x|+|tx| over disjoint nonzero pairs on the line):")
    out.append("    w  #{wmin<=w}  bound sum_{j<=w}C(n,j)(2^j-2)  share(wmin<=w)  rest/2^n  max R outside")
    for w in range(2, n + 1):
        m = wmin <= w
        bnd = sum(comb(n, j) * (2 ** j - 2) for j in range(2, w + 1))
        rest = float(np.sum(R1[~m] ** 2)) / q
        mo = float(R1[~m].max() + 1) if (~m).any() else 1.0
        out.append("    %2d %9d %12d  %.4f  %.4f  %.3f" % (w, int(m.sum()), bnd, float(np.sum(R1[m] ** 2)) / Sig, rest, mo))
        if not (~m).any() or w > n // 2 + 2:
            break
    hi = {}
    rho = {}
    for line in lev:
        p = line.split()
        if p and p[0] == "hi":
            hi[int(p[1])] = float(p[2])
        elif p and p[0].isdigit():
            rho[int(p[0])] = (float(p[1]), float(p[2]), float(p[3]))
    s = "  sum_t R^{>w}(t)^2/2^n:"
    for d in (0.05, 0.1, 0.2, 0.25, 0.3, 0.4):
        w = floor(d * n)
        s += "  w=%d(%.2fn) %.4f" % (w, d, hi[w])
    out.append(s)
    out.append("  per-level rho_j = (sum_t N_j^2 - D_j)/(D_j^2/(q-2)), and mass share C(n,j)/2^n of level j:")
    out.append("    " + " ".join("%d:%.3f" % (j, rho[j][2]) for j in range(2, n + 1)))
    bulk = [rho[j][2] for j in range(2, n + 1) if comb(n, j) >= 0.01 * 2 ** n]
    out.append("    max rho_j over levels with mass >= 1%%: %.3f" % max(bulk))
    # excess collinear partners per point: E_j = (sum_t N_j^2 - D_j^2/(q-2)) / D_j
    E = {j: (rho[j][1] - rho[j][0] ** 2 / (q - 2)) / rho[j][0] for j in range(2, n + 1) if rho[j][0] > 0}
    jm = max(E, key=E.get)
    out.append("  excess per point E_j = (sum_t N_j^2 - D_j^2/(q-2))/D_j: " + " ".join("%d:%.2f" % (j, E[j]) for j in sorted(E)))
    out.append("    max_j E_j = %.2f at j=%d;  max_j E_j / n = %.3f" % (E[jm], jm, E[jm] / n))
    # B1: powers of x versus the chain lower bound of 321 L5 (unit columns i < n - j, sigma(i) = i + j)
    def zpath(m):
        a, b = 1.0, 1.25
        if m == 0:
            return 1.0
        for _ in range(m - 1):
            a, b = b, b + a / 4
        return b
    v = 1; vi = 1; rows = []
    for j in range(1, n):
        v = mul(v, 2); vi = mul(vi, xi)
        Z = 1.0
        for r in range(j):
            Z *= zpath(len(range(r, n - j, j)))
        rows.append("%d:%.3f/%.3f/%.3f" % (j, R1[v - 1] + 1, R1[vi - 1] + 1, Z))
    out.append("  B1 R(x^j)/R(x^-j)/chain bound Z_j: " + " ".join(rows))
    return "\n".join(out)

for a in sys.argv[1:]:
    print(run(a if not a.isdigit() else "poly" + a))
