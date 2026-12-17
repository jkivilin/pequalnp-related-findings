"""Truth tables (hex, bit t = f(row t), x_i = bit i of t) for the D4 candidates."""
import sys
def tab(n, pred):
    return format(sum(1 << t for t in range(1 << n) if pred([(t >> i) & 1 for i in range(n)])), 'x')
G1ST = "0 0 0 0 0 0 1 1 0 1 0 1 1 1 1 0 0 1 1 1 0 1 1 0 0 1 1 0 1 0 0 0".split()  # GHKK Lemma 4, t = 0..31
def g1st(x):
    t = sum(b << i for i, b in enumerate(x)); return G1ST[t] == "1"
jobs = []
for n in range(2, 6):
    for r in range(3): jobs.append(("mod3_%d_n%d" % (r, n), n, tab(n, lambda x, r=r: sum(x) % 3 == r)))
    for r in range(4): jobs.append(("mod4_%d_n%d" % (r, n), n, tab(n, lambda x, r=r: sum(x) % 4 == r)))
for n in range(3, 6):
    jobs.append(("thr2_n%d" % n, n, tab(n, lambda x: sum(x) >= 2)))
    jobs.append(("maj_n%d" % n, n, tab(n, lambda x: 2 * sum(x) > n))) if n % 2 else None
jobs.append(("g1st_n5", 5, tab(5, g1st)))
for i in range(5):
    for b in (0, 1):
        def fr(y, i=i, b=b):
            x = y[:i] + [b] + y[i:]; return g1st(x)
        jobs.append(("g1st_x%d=%d_n4" % (i, b), 4, tab(4, fr)))
for name, n, t in jobs:
    print(name, n, t)
