#!/usr/bin/env python3
"""Projects 165 and 166: exact and numerical checks.

L1  (166) The finite lemma.  For random and adversarial designated-member maps f on the
    k-subsets of U, the recursion of the post returns S with 3|S| <= |U| + 8k^2 such that
    every x outside S has a (k-1)-set T inside S with f(T + x) = x.  k = 2, 3; |U| up to 60.
    Also: some group has more than 3(k-1) members whenever |U| > 4k^2.
L2  (166) The compression step: for random "compressors" (arbitrary maps from subsets of
    [k] to k-1 bits) two distinct subsets collide; exhaustive for k <= 4 over a sample.
L3  (165, 166) Hoeffding numbers and sizes: 2k exp(-4n) <= 2^-n; sizes n^(1+3e+3d) against n^c
    for e = floor((c - sqrt c)/3), and k n^(1+3d) against n^c for k = n^(c - g), g = ceil(sqrt c).
L4  (165, mine) The ladder: D(t, s) = [s < g(t)] with g(t) = clip(c0 + a ln(1 - t)), density 2/3.
    An adversary that always deletes the current top child whenever it does not lead the
    second by more than lam (the first k children in order), keeping k - 1 prefixes.  The
    pool maximum after R depths, for lam R k from 0.25 to 8: when does it reach 0?"""
import itertools, math, random
random.seed(165)

def lemma(U, k, f):
    U = sorted(U); m = len(U)
    if m <= 4 * k * k: return set(U), {}
    groups = {}
    for A in itertools.combinations(U, k):
        w = f(A); T = tuple(x for x in A if x != w); groups.setdefault(T, []).append(w)
    T, W = max(groups.items(), key=lambda kv: len(kv[1]))
    assert len(W) > 3 * (k - 1) and len(set(W)) == len(W) and not (set(W) & set(T))
    S, wit = lemma([x for x in U if x not in W], k, f)
    S = S | set(T)
    for w in W: wit[w] = T
    return S, wit
print("L1")
cnt = 0
for k, sizes in ((2, (17, 25, 40, 60)), (3, (37, 45))):
    for m in sizes:
        for mode in ("random", "max", "hash"):
            table = {}
            def f(A, mode=mode):
                if A not in table:
                    table[A] = random.choice(A) if mode == "random" else (max(A) if mode == "max" else A[hash(A) % len(A)])
                return table[A]
            S, wit = lemma(range(m), k, f)
            assert 3 * len(S) <= m + 8 * k * k
            for x in range(m):
                if x not in S:
                    T = wit[x]; assert set(T) <= S and len(T) == k - 1 and f(tuple(sorted(T + (x,)))) == x
            cnt += 1
print(f"  {cnt} instances (k = 2 with |U| = 17..60, k = 3 with |U| = 37, 45; random, 'largest element' and hashed f): S within the bound and every discarded point has a witness inside S")

print("L2")
cnt = 0
for k in (2, 3, 4):
    subsets = list(range(1 << k))
    for _ in range(2000):
        out = {P: random.randrange(1 << (k - 1)) for P in subsets}
        seen = {}; found = None
        for P in subsets:
            if out[P] in seen: found = (seen[out[P]], P); break
            seen[out[P]] = P
        assert found and found[0] != found[1] and (found[0] ^ found[1]); cnt += 1
print(f"  {cnt} random maps from the 2^k subsets to k - 1 bits (k = 2, 3, 4): two distinct subsets collide, and their symmetric difference is nonempty")

print("L3")
for n in (100, 10 ** 4):
    print(f"  n = {n}: ln(2 k exp(-4n)) with k = n^20: {math.log(2) + 20 * math.log(n) - 4 * n:.0f} <= ln 2^-n = {-n * math.log(2):.0f}")
for d in (2, 5):
    for c in (64, 400, 2500):
        e = math.floor((c - math.sqrt(c)) / 3); g = math.ceil(math.sqrt(c))
        print(f"  d = {d}, c = {c}: post 20341878: e = {e}, size exponent 1 + 3e + 3d = {1 + 3 * e + 3 * d} <= c: {1 + 3 * e + 3 * d <= c}; "
              f"post 20341982: k = n^{c - g}, size exponent c - g + 1 + 3d = {c - g + 1 + 3 * d} <= c: {c - g + 1 + 3 * d <= c}")

print("L4")
def run(k, R, lam_units):
    lam = lam_units / (R * k); a = 0.9 * lam * (k - 1)
    # density: integral over u in (0,1] of clip(c0 + a ln u) = c0 - a + a u_min, u_min = exp(-c0/a); solve for 2/3
    c0 = 2 / 3 + a
    for _ in range(60): c0 = 2 / 3 + a - a * math.exp(-c0 / a)
    if c0 > 1: return None
    umin = math.exp(-c0 / a)
    def G(u):                                    # integral of clip(c0 + a ln v) over (0, u]
        if u <= umin: return 0.0
        return (c0 * u + a * (u * math.log(u) - u)) - (c0 * umin + a * (umin * math.log(umin) - umin))
    def F(j, i):                                 # average of g over the j-th interval from the right at depth i (j = 1 is rightmost)
        hi = j * 2.0 ** -i; lo = (j - 1) * 2.0 ** -i
        return (G(hi) - G(lo)) * 2.0 ** i
    pool = [1]                                   # positions j (from the right) at the current depth
    for i in range(1, R + 1):
        children = sorted({2 * j for j in pool} | {2 * j - 1 for j in pool}, reverse=True)   # leftmost (largest F) first
        vals = {j: F(j, i) for j in children}
        while len(children) >= k:
            batch = children[:k]; top = batch[0]; second = max(vals[j] for j in batch[1:])
            if vals[top] - second <= lam: children.remove(top)
            else: children.remove(batch[1])     # the leader is protected: delete another child
        pool = children
    return max(F(j, R) for j in pool)
for k in (16, 64):
    for R in (30, 45):
        row = []
        for lu in (0.25, 0.5, 1, 2, 4, 8):
            v = run(k, R, lu); row.append(f"{lu}: " + ("n/a" if v is None else f"{v:.3f}"))
        print(f"  k = {k}, R = {R}: final pool maximum for lam R k = " + "; ".join(row))
