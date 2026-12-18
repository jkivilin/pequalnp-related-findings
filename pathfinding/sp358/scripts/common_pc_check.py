"""Exhaustive check for NOTES.md, Target 2: do the n deletions of a slice share pseudo-complements?

H_i(x) = F(x with x_i := 0), F = band f a 1 (f on weight a, 0 below, 1 above). A single circuit computing
all H_i, with one function h_j in place of NOT x_j for all outputs, needs for every j an h_j with
H_i|x_j=0 <= h_j <= H_i|x_j=1 for every output i that may read x_j (here: every i != j; for i = j the output
does not depend on x_j). Such h_j exists iff max_i H_i|x_j=0 <= min_i H_i|x_j=1 pointwise.
Checked: f = x_2 at n = 3, a = 1 (the example in NOTES), then every monotone f on n <= 4 and every a.
"""
import itertools

def monotone_functions(n):
    rows = list(itertools.product([0, 1], repeat=n))
    idx = {x: k for k, x in enumerate(rows)}
    le = [(idx[x], idx[y]) for x in rows for y in rows if all(p <= q for p, q in zip(x, y))]
    for bits in range(1 << (1 << n)):
        T = [(bits >> k) & 1 for k in range(1 << n)]
        if all(T[p] <= T[q] for p, q in le):
            yield rows, idx, T

def shared_exists(n, rows, idx, f, a):
    def F(x):
        w = sum(x)
        return 0 if w < a else 1 if w >= a + 1 else f[idx[x]]
    def H(i, x):
        return F(tuple(0 if k == i else x[k] for k in range(n)))
    fails = []
    for j in range(n):
        for x in rows:
            x0 = tuple(0 if k == j else x[k] for k in range(n))
            x1 = tuple(1 if k == j else x[k] for k in range(n))
            lo = max(H(i, x0) for i in range(n) if i != j) if n > 1 else 0
            hi = min(H(i, x1) for i in range(n) if i != j) if n > 1 else 1
            if lo > hi:
                fails.append((j, x))
    return fails

# the example: f = x_2 (index 1), n = 3, a = 1
n = 3
rows = list(itertools.product([0, 1], repeat=n))
idx = {x: k for k, x in enumerate(rows)}
f = [x[1] for x in rows]
ex = shared_exists(n, rows, idx, f, 1)
print("example f=x_2, n=3, a=1: failing (j, x):", ex[:6], "count", len(ex))
assert ex, "expected a failure"

for n in range(2, 5):
    tot = bad = 0
    for rows, idx, T in monotone_functions(n):
        for a in range(0, n + 1):
            tot += 1
            if shared_exists(n, rows, idx, T, a):
                bad += 1
    print(f"n={n}: (monotone f, a) pairs {tot}, without a shared family {bad}")

# The two families named in NOTES are pseudo-complements for F2 = band f a 2:
# deletions of the lower slice, h_i(x) = band f a 1 (x with x_i := 0), and
# insertions of the upper slice, h_i(x) = band f (a+1) 1 (x with x_i := 1).
def band(n, idx, f, a, w):
    def g(x):
        k = sum(x)
        return 0 if k < a else 1 if k >= a + w else f[idx[x]]
    return g

for n in range(1, 5):
    cnt = 0
    for rows, idx, T in monotone_functions(n):
        for a in range(0, n + 1):
            F2 = band(n, idx, T, a, 2)
            lo1 = band(n, idx, T, a, 1)
            up1 = band(n, idx, T, a + 1, 1)
            for i in range(n):
                for x in rows:
                    x0 = tuple(0 if k == i else x[k] for k in range(n))
                    x1 = tuple(1 if k == i else x[k] for k in range(n))
                    for h in (lo1(x0), up1(x1)):
                        assert F2(x0) <= h <= F2(x1), (n, T, a, i, x)
            cnt += 1
    print(f"n={n}: both families are pseudo-complements for band f a 2, all {cnt} (monotone f, a) pairs")
print("ALL DONE")
