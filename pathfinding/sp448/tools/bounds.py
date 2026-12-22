#!/usr/bin/env python3
"""SP448: evaluate the lower bounds of PROOF.md (Theorems A, B) as integers.  Self-contained; python3 -I.
Usage: bounds.py KMAX
  A_xfree(k) = ceil(k + log2 k - 3)                                       circuits reading no x_v, v in S
  A_gen(k)   = min_w ceil(max(k + w - 1, (k + w)(1 - 2/(k - w)) + log2(k - w) - 1))   all circuits
               (w = |W| = number of v in S with x_v read; second term only when k - w >= 3)
  B_xfree(k) = ceil(k + sqrt((k - 2)/6) - 25/12)                           conditional on Sergeev's theorem
  B_gen(k)   = min_w ceil(max(k + w - 1, k + sqrt((k - w - 2)/6) - 25/12))
  AB_gen(k)  = min_w ceil(max(k + w - 1, (k + w)(1 - 2/(k - w)) + log2(k - w) - 1, k + sqrt((k-w-2)/6) - 25/12))
Freshness (PROOF.md Section 1.3): a circuit with g <= L - 1 gates (L the bound to be proved) has fresh w, w'
when n >= max(2(L - 1) + 6, k + (L - 1) + 3); the script reports the least k0 such that n = 3k suffices for all
k0 <= k <= KMAX.
"""
import sys, math

def ceil_eps(x): return math.ceil(x - 1e-9)
def A_x(k): return ceil_eps(k + math.log2(k) - 3)
def gen(k, terms):
    """min over w of ceil(max(k + w - 1, t(k, w) for t in terms)); a term is used only when k - w >= 3.
    For w > log2 k + sqrt k + 3 the first term exceeds the value at w = 0, so w stops there."""
    best = None
    for w in range(0, min(k, int(math.log2(k) + math.sqrt(k)) + 3) + 1):
        vals = [k + w - 1] + ([t(k, w) for t in terms] if k - w >= 3 else [])
        v = ceil_eps(max(vals))
        best = v if best is None else min(best, v)
    return best
tA = lambda k, w: (k + w) * (1 - 2 / (k - w)) + math.log2(k - w) - 1
tB = lambda k, w: k + math.sqrt((k - w - 2) / 6) - 25 / 12
def B_x(k): return ceil_eps(k + math.sqrt((k - 2) / 6) - 25 / 12)

if __name__ == "__main__":
    kmax = int(sys.argv[1])
    show = sorted(set([5, 6, 7, 8, 9, 10, 12, 16, 17, 20, 24, 32, 48, 64, 100, 128, 200, 256, 300, 400, 500,
                       512, 1000, 2000, 5000, 10000, 10 ** 5]) | {kmax})
    print("k | sp431 k+1 | A_xfree | A_gen | B_xfree | B_gen | AB_gen | AB_gen - k")
    first_A = first_B = first_Bg = first_ABg = first_B37 = None; k0 = None; mism = []
    for k in range(5, kmax + 1):
        ax, ag = A_x(k), (gen(k, [tA]) if k <= 20000 or k in show else None)
        bx = B_x(k)
        if ag is not None and ag != ax: mism.append(k)
        if first_A is None and ax > k + 1: first_A = k
        if first_B is None and bx > ax: first_B = k
        if k <= 20000:
            if first_Bg is None and gen(k, [tB]) > ax: first_Bg = k
            if first_ABg is None and gen(k, [tA, tB]) > ax: first_ABg = k
            if first_B37 is None and ceil_eps(k + math.sqrt((k - 2) / 6) - 37 / 12) > ax: first_B37 = k
        if k in show:
            bg, abg = gen(k, [tB]), gen(k, [tA, tB])
            print(f"{k} | {k + 1} | {ax} | {ag} | {bx} | {bg} | {abg} | {abg - k}")
        L = max(ax, bx)
        need = max(2 * (L - 1) + 6, k + (L - 1) + 3)
        if 3 * k < need: k0 = None
        elif k0 is None: k0 = k
    print(f"first k with A_xfree > k + 1: {first_A}")
    print(f"first k with B_xfree > A_xfree: {first_B}")
    print(f"first k with B_gen > A_xfree: {first_Bg}; AB_gen > A_xfree: {first_ABg}; "
          f"ceil(k + sqrt((k-2)/6) - 37/12) > A_xfree: {first_B37}")
    print(f"k (<= 20000) where A_gen < A_xfree: {mism[:40]}{' ...' if len(mism) > 40 else ''} (count {len(mism)})")
    print(f"n = 3k suffices for freshness for all k in [{k0}, {kmax}]")
