"""Join the exact 4-input tables: AND/OR/NOT circuit size with NOT counted (side project 376), AND/OR
gates with NOT free (aigfree.py of this project), De Morgan formula size in leaves (side project 382),
and gamma, beta, PV (382). All tables index a function by its truth table as a 16-bit integer, bit r =
value at row r, input i = bit i of r (same convention in every source; checked on the projections).
Usage: join.py LIB4.json AIGFREE.jsonl FSIZE4.npy BGM_N4.json PV_CAP40.npy OUT.json
Prints the report. Self-contained (needs numpy).
"""
import collections
import itertools
import json
import sys

import numpy as np

NI, FULL = 4, 0xFFFF
PROJ = [sum(1 << r for r in range(16) if r >> i & 1) for i in range(NI)]


def permute(t, p):
    out = 0
    for r in range(16):
        if t >> r & 1:
            out |= 1 << sum(((r >> i) & 1) << p[i] for i in range(NI))
    return out


PERMS = list(itertools.permutations(range(NI)))


def canon(t):
    return min(permute(t, p) for p in PERMS)


def negin(t, i):
    out = 0
    for r in range(16):
        if t >> r & 1:
            out |= 1 << (r ^ (1 << i))
    return out


def npn(t):
    best = None
    for mask in range(16):
        u = t
        for i in range(NI):
            if mask >> i & 1:
                u = negin(u, i)
        for v in (u, FULL ^ u):
            c = canon(v)
            best = c if best is None or c < best else best
    return best


def depends_all(t):
    return all(negin(t, i) != t for i in range(NI))


def pearson(x, y):
    x, y = np.asarray(x, float), np.asarray(y, float)
    return float(np.corrcoef(x, y)[0, 1])


def rank(x):
    x = np.asarray(x)
    order = np.argsort(x, kind="stable")
    r = np.empty(len(x))
    i = 0
    xs = x[order]
    while i < len(x):
        j = i
        while j + 1 < len(x) and xs[j + 1] == xs[i]:
            j += 1
        r[order[i:j + 1]] = (i + j) / 2
        i = j + 1
    return r


def names():
    n = {}
    cnt = [bin(r).count("1") for r in range(16)]
    def tab(pred):
        return sum(1 << r for r in range(16) if pred(r))
    n[tab(lambda r: cnt[r] % 2 == 1)] = "parity (XOR of 4)"
    n[tab(lambda r: cnt[r] % 2 == 0)] = "even parity (XNOR of 4)"
    for k in range(1, 5):
        n[tab(lambda r: cnt[r] >= k)] = f"threshold >= {k} of 4" + (" (OR)" if k == 1 else " (AND)" if k == 4 else "")
        n[tab(lambda r: cnt[r] == k)] = f"exactly {k} of 4"
    n[tab(lambda r: cnt[r] == 0)] = "NOR of 4 (exactly 0)"
    n[tab(lambda r: cnt[r] in (0, 4))] = "all equal"
    n[tab(lambda r: cnt[r] in (1, 2))] = "1 or 2 of 4"
    n[tab(lambda r: (r >> (1 + (r & 1))) & 1)] = "2:1 multiplexer (3 inputs)"
    n[tab(lambda r: ((r & 3) + ((r >> 2) & 3)) >> 2 & 1)] = "carry of 2-bit + 2-bit"
    n[tab(lambda r: ((r & 3) * ((r >> 2) & 3)) >> 1 & 1)] = "bit 1 of 2-bit x 2-bit product"
    n[tab(lambda r: ((r & 3) * ((r >> 2) & 3)) >> 2 & 1)] = "bit 2 of 2-bit x 2-bit product"
    n[tab(lambda r: (r & 3) == ((r >> 2) & 3))] = "equality of two 2-bit numbers"
    n[tab(lambda r: (r & 3) < ((r >> 2) & 3))] = "2-bit less-than"
    n[tab(lambda r: ((r & 1) ^ (r >> 1 & 1)) & ((r >> 2 & 1) ^ (r >> 3 & 1)))] = "(a XOR b) AND (c XOR d)"
    n[tab(lambda r: ((r & 1) ^ (r >> 1 & 1)) | ((r >> 2 & 1) ^ (r >> 3 & 1)))] = "(a XOR b) OR (c XOR d)"
    n[tab(lambda r: ((r & 1) & (r >> 1 & 1)) ^ ((r >> 2 & 1) & (r >> 3 & 1)))] = "ab XOR cd (inner product)"
    n[tab(lambda r: (cnt[r & 7] % 2) & (r >> 3 & 1))] = "(XOR of 3) AND d"
    n[tab(lambda r: cnt[r & 7] >= 2)] = "majority of 3"
    n[tab(lambda r: cnt[r & 7] % 2 == 1)] = "XOR of 3"
    n[tab(lambda r: cnt[r & 3] % 2 == 1)] = "XOR of 2"
    by_npn = {}
    for t, s in n.items():
        by_npn.setdefault(npn(t), s)
    return n, by_npn


def main():
    lib = json.load(open(sys.argv[1]))
    aig = {}
    for l in open(sys.argv[2]):
        r = json.loads(l)
        aig[r["rep"]] = r.get("andor")
    fs = np.load(sys.argv[3])
    bgm = {r["f"]: r for r in json.load(open(sys.argv[4]))["records"]}
    pv = np.load(sys.argv[5])
    fails = []
    for i in range(NI):
        if fs[PROJ[i]] != 1 or lib[str(PROJ[i])]["size"] != 0:
            fails.append(("projection", i))
    C = np.zeros(65536, int)      # circuit size, NOT counted
    A = np.zeros(65536, int)      # AND/OR gates, NOT free
    L = fs.astype(int)            # formula leaves
    cache = {}
    for t in range(1, FULL):
        C[t] = lib[str(t)]["size"]
        c = cache.get(t)
        if c is None:
            c = canon(t)
            for p in PERMS:
                cache[permute(t, p)] = c
        if aig.get(c) is None:
            fails.append(("no aigfree value", t))
        A[t] = aig[c]
    T = np.arange(1, FULL)
    nonproj = np.array([t for t in T if L[t] > 1])
    print(f"functions: {len(T)} non-constant; {len(nonproj)} of them not a literal")
    # consistency laws between the measures
    v1 = int(np.sum(A[T] > L[T] - 1))
    v2 = int(np.sum(A[T] > C[T]))
    v3 = int(np.sum(C[T] > A[T] + (A[T] + 4)))
    if v1 or v2 or v3:
        fails.append(("law violations", v1, v2, v3))
    print(f"laws: andor <= leaves - 1 violated {v1} times; andor <= circuit violated {v2}; circuit <= 2 andor + 4 violated {v3}")
    print("histogram circuit size (NOT counted):", sorted(collections.Counter(C[T].tolist()).items()))
    print("histogram AND/OR gates (NOT free):  ", sorted(collections.Counter(A[T].tolist()).items()))
    print("histogram formula leaves:           ", sorted(collections.Counter(L[T].tolist()).items()))
    print("NOT gates in the optimal count, circuit - andor:", sorted(collections.Counter((C[T] - A[T]).tolist()).items()))
    for name, X in (("circuit size (NOT counted)", C), ("AND/OR gates (NOT free)", A)):
        print(f"\njoint distribution: rows = {name}, columns = formula leaves 1..16")
        mx = int(X[T].max())
        M = np.zeros((mx + 1, 17), int)
        for t in T:
            M[X[t], L[t]] += 1
        print("      " + " ".join(f"{l:5d}" for l in range(1, 17)))
        for x in range(mx + 1):
            if M[x].sum():
                lo = min(l for l in range(17) if M[x, l]); hi = max(l for l in range(17) if M[x, l])
                print(f"{x:4d}: " + " ".join(f"{M[x, l]:5d}" for l in range(1, 17)) + f"   leaves {lo}..{hi}")
        dist = sum(1 for x in range(mx + 1) if M[x].sum() and np.count_nonzero(M[x]) > 1)
        print(f"rows with more than one formula size: {dist} of {sum(1 for x in range(mx + 1) if M[x].sum())}")
    nm, by_npn = names()
    def label(t):
        return nm.get(t) or ("NPN class of " + by_npn[npn(t)] if npn(t) in by_npn else "")
    def classes(ts):
        seen = {}
        for t in ts:
            seen.setdefault(canon(int(t)), int(t))
        return seen
    def show(title, key, ts):
        cl = classes(ts)
        print(f"{title}: {len(ts)} functions in {len(cl)} permutation classes, {len({npn(c) for c in cl})} NPN classes")
        for c in sorted(cl)[:12]:
            print(f"   {c:5d} = 0x{c:04x}: circuit {C[c]}, andor {A[c]}, leaves {L[c]}  {label(c)}")
    # like-for-like: formula AND/OR gates (leaves - 1) against circuit AND/OR gates (NOT free)
    G = L - 1
    d = (G - A)[nonproj]; print(f"\nformula gates - circuit gates (both NOT free): max {d.max()}, mean {d.mean():.3f}; equal for {int(np.sum(d == 0))} functions")
    print("  histogram:", sorted(collections.Counter(d.tolist()).items()))
    show("  largest difference", None, nonproj[d == d.max()])
    nz = np.array([t for t in nonproj if A[t] > 0])
    ratio = G[nz] / A[nz]; print(f"largest ratio formula gates / circuit gates (NOT free): {ratio.max():.4f}")
    show("  largest ratio", None, nz[ratio == ratio.max()])
    # mixed conventions, as asked: leaves against circuit gates with NOT counted
    nz2 = np.array([t for t in T if C[t] > 0])
    r2 = L[nz2] / C[nz2]; print(f"\nleaves / circuit size (NOT counted; mixed conventions): max {r2.max():.4f}, min {r2.min():.4f}")
    show("  largest ratio", None, nz2[r2 == r2.max()])
    show("  smallest ratio", None, nz2[r2 == r2.min()])
    d2 = (L - C)[T]; print(f"leaves - circuit size (NOT counted): max {d2.max()}, min {d2.min()}")
    show("  largest difference", None, T[d2 == d2.max()])
    show("  most negative difference", None, T[d2 == d2.min()])
    print("\nnamed functions:")
    for t, s in sorted(nm.items(), key=lambda kv: kv[1]):
        if 0 < t < FULL:
            print(f"   {s:34s} 0x{t:04x}: circuit {C[t]:2d}, andor {A[t]:2d}, leaves {L[t]:2d}")
    # correlations
    print(f"\ncorrelation over {len(T)} functions: circuit~leaves {pearson(C[T], L[T]):.3f} (rank {pearson(rank(C[T]), rank(L[T])):.3f}); "
          f"andor~leaves {pearson(A[T], L[T]):.3f} (rank {pearson(rank(A[T]), rank(L[T])):.3f}); circuit~andor {pearson(C[T], A[T]):.3f}")
    F = np.array(sorted(bgm))
    if not all(depends_all(int(t)) for t in F[:2000]):
        fails.append("bgm record for a function not depending on all inputs")
    g = np.array([bgm[t]["gamma"] for t in F]); b = np.array([bgm[t]["beta"] for t in F])
    print(f"topological invariants: {len(F)} functions depending on all 4 inputs")
    for name, X in (("formula leaves", L), ("circuit size (NOT counted)", C), ("AND/OR gates (NOT free)", A)):
        print(f"   gamma ~ {name}: {pearson(g, X[F]):.3f} (rank {pearson(rank(g), rank(X[F])):.3f});  beta ~ {name}: {pearson(b, X[F]):.3f} (rank {pearson(rank(b), rank(X[F])):.3f})")
    P = np.array([t for t in F if pv[t] > 0])
    print(f"PV known exactly (<= 40) for {len(P)} of them; on those:")
    for name, X in (("formula leaves", L), ("circuit size (NOT counted)", C), ("AND/OR gates (NOT free)", A)):
        print(f"   PV ~ {name}: {pearson(pv[P], X[P]):.3f} (rank {pearson(rank(pv[P]), rank(X[P])):.3f});  log2 PV ~ {name}: {pearson(np.log2(pv[P].astype(float)), X[P]):.3f}")
    out = {str(int(t)): {"circuit": int(C[t]), "andor": int(A[t]), "leaves": int(L[t])} for t in T}
    json.dump(out, open(sys.argv[6], "w"))
    print("\n" + ("ALL OK" if not fails else "FAILED: " + repr(fails[:5])))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
