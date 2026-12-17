"""Braun's Theorem 9.1 bound for bit-PHP with U = L_k, as a function of l.

Separation of L_k at degree B is Braun's Theorem 5.7 (needs 1<=k<=B, 4(k-1)<n,
2B-1<=n). Theorem 9.1 with the C(m,2) compact clauses (width w=l):
D = max(2h+w, 4h+1), B = k(D+1), h(k+1)+1 <= v, and
    dim U <= (3S + |J|) * C(v - h(k+1) - 1 + k, k).
So S >= (dim U / C(v-h(k+1)-1+k, k) - |J|) / 3.
For each k the largest admissible h is best (smaller binomial), so we scan k
and take h maximal. Exact integer arithmetic for l <= 9; for larger l, log2 via
lgamma (double precision) with dim L_k >= C(m,k) l^k, which keeps the S bound valid.
"""
import sys
from fractions import Fraction
from math import comb, lgamma, log, log2


def lbinom(a, b):
    return (lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)) / log(2)


def hmax(n, l, k, v):
    best = None
    h = 1
    # D = 4h+1 once h >= (l-1)/2; below that D = 2h+l
    while True:
        D = max(2 * h + l, 4 * h + 1)
        if 2 * k * (D + 1) - 1 > n or h * (k + 1) + 1 > v:
            return best
        best = h
        h += 1 if h < l else max(1, h // 64)


def hmax_fast(n, l, k, v):
    lo, hi = 0, n
    ok = lambda h: h >= 1 and 2 * k * (max(2 * h + l, 4 * h + 1) + 1) - 1 <= n and h * (k + 1) + 1 <= v
    if not ok(1):
        return None
    lo = 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if ok(mid):
            lo = mid
        else:
            hi = mid - 1
    return lo


def main(lmax):
    for l in range(2, lmax + 1):
        n = 2 ** l
        m = n + 1
        v = m * l
        J = comb(m, 2)
        kmax = (n + 1) // 12
        if l <= 9:
            best = None
            for k in range(1, kmax + 1):
                if not 4 * (k - 1) < n:
                    break
                h = hmax_fast(n, l, k, v)
                if h is None:
                    break
                dimL = sum(comb(m, j) * l ** j for j in range(k + 1))
                S = (Fraction(dimL, comb(v - h * (k + 1) - 1 + k, k)) - J) / 3
                if best is None or S > best[0]:
                    best = (S, h, k)
            if best is None:
                print(f"l={l:2d} exact: no admissible (h,k)", flush=True)
            else:
                S, h, k = best
                sgn = "S > 2^%.2f" % log2(S) if S > 0 else "bound <= 0 (vacuous)"
                print(f"l={l:2d} exact: best k={k} h={h}: {sgn}", flush=True)
            continue
        ks = set()
        k = 1
        while k <= kmax:
            ks.add(k)
            k = max(k + 1, int(k * 1.002))
        best = None
        for k in sorted(ks):
            h = hmax_fast(n, l, k, v)
            if h is None:
                break
            margin = lbinom(m, k) + k * log2(l) - lbinom(v - h * (k + 1) - 1 + k, k) - log2(J)
            if best is None or margin > best[0]:
                best = (margin, h, k)
        margin, h, k = best
        print(f"l={l:2d} float: best k~{k} h={h}: log2(dimL/binom) - log2|J| = {margin:.2f}"
              f" -> {'positive bound' if margin > 0 else 'vacuous'}", flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 40)
