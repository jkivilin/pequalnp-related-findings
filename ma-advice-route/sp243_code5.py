# Side project 243, post 20354379: even-weight length-5 code E, one-copy inequality,
# tensorization, the t = 5/3 bound and the sharp rate. Self-contained.
import itertools, math, sys
from fractions import Fraction as Fr
import numpy as np
from mpmath import mp, iv, mpf, log, findroot
mp.dps = 50; iv.dps = 50
FAIL = []
def check(name, c, detail=""):
    if not c: FAIL.append(name)
    print(("PASS " if c else "FAIL ") + name + ("  " + detail if detail else ""), flush=True)
E = [w for w in range(32) if bin(w).count('1') % 2 == 0]
wt = lambda w: bin(w).count('1')
dist = np.array([[wt(a ^ b) for b in E] for a in E])
check("|E| = 16, distances in {0,2,4}", len(E) == 16 and set(dist.flatten()) == {0, 2, 4})
far = [set(j for j in range(16) if dist[i, j] == 4) for i in range(16)]
check("each word has 5 far neighbours", all(len(s) == 5 for s in far))
check("distinct words share <= 2 far neighbours",
      all(len(far[i] & far[j]) <= 2 for i in range(16) for j in range(16) if i != j))
def M(t):  # the claimed one-copy constant, exact for rational t
    return ((1 + t) * (1 + 1 / t) / 4) ** 5 * (1 - ((t - 1) / (t + 1)) ** 10)
check("M(5/3) = 13981/10125", M(Fr(5, 3)) == Fr(13981, 10125))
# Hamming-weight witness gives exactly M(t)
for t in (Fr(5, 4), Fr(5, 3), Fr(2), Fr(7, 2)):
    EU = sum(t ** wt(w) for w in E) / 16; EV = sum(t ** (-wt(w)) for w in E) / 16
    check("weight witness = M(t) at t=%s" % t, EU * EV == M(t))
# (a,b) case analysis: enumerate every {0,2,4}-valued 1-Lipschitz f (A = level 0, B = level 4)
def phi_levels(f, t):
    return sum(t ** (f[i] - f[j]) for i in range(16) for j in range(16)) / 256
pairs = set()
for maskA in range(1 << 16):
    A = [i for i in range(16) if maskA >> i & 1]
    common = set(range(16)) - set(A)
    for i in A: common &= far[i]
    common = sorted(common)
    for r in range(len(common) + 1):
        for B in itertools.combinations(common, r):
            pairs.add((len(A), len(B)))
allowed = sorted(pairs)
pred = sorted({(a, b) for a in range(17) for b in range(17 - a)
               if a * b == 0 or (min(a, b) == 1 and max(a, b) <= 5) or (a == b == 2)})
check("realizable (a,b) = the post's case list", allowed == pred, "%d pairs" % len(allowed))
zs = [Fr(1, 100), Fr(1, 3), Fr(1), Fr(5), Fr(40)]
ok = all((a + b) * (16 - a - b) + 4 * a * b <= 80 and a * b <= 5 for a, b in allowed)
check("coefficients bounded by (80, 5) over all allowed (a,b)", ok)
# exact product formula check on random level patterns
rng = np.random.default_rng(5)
okf = True
for _ in range(200):
    a = int(rng.integers(0, 17)); b = int(rng.integers(0, 17 - a)); c = 16 - a - b
    t = Fr(int(rng.integers(2, 9)), int(rng.integers(1, 2)) + 1)
    if t <= 1: t = Fr(3, 2)
    z = t * t + 1 / (t * t) - 2
    lhs = (a / t ** 2 + c + b * t ** 2) * (a * t ** 2 + c + b / t ** 2) / 256
    rhs = 1 + (((a + b) * (16 - a - b) + 4 * a * b) * z + a * b * z * z) / 256
    okf &= lhs == rhs
check("product formula 1 + ([(a+b)(16-a-b)+4ab]z + ab z^2)/256 (exact, 200 cases)", okf)
check("max formula equals M(t)", all(1 + (80 * (t*t + 1/(t*t) - 2) + 5 * (t*t + 1/(t*t) - 2) ** 2) / 256 == M(t)
                                     for t in (Fr(5, 4), Fr(5, 3), Fr(3), Fr(11, 2))))
# vertices of the Lipschitz polytope {f(0)=0, f(a)-f(b) <= d(a,b)}: sample by random LPs
from scipy.optimize import linprog
rows = []; rhs = []
for i in range(16):
    for j in range(16):
        if i != j:
            r = np.zeros(16); r[i] = 1; r[j] = -1; rows.append(r); rhs.append(dist[i, j])
Aub = np.array(rows); bub = np.array(rhs, dtype=float)
Aeq = np.zeros((1, 16)); Aeq[0, 0] = 1
even_ok = True; best = {}
tt = [1.25, 5 / 3, 2.0, 3.5]
for _ in range(3000):
    c = rng.standard_normal(16)
    res = linprog(c, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=[0], bounds=[(None, None)] * 16, method='highs')
    f = res.x
    if np.max(np.abs(f - 2 * np.round(f / 2))) > 1e-7: even_ok = False
    for t in tt:
        v = float(np.sum(t ** (f[:, None] - f[None, :]))) / 256
        best[t] = max(best.get(t, 0), v)
check("3000 LP vertices all even-valued", even_ok)
check("max over sampled vertices <= M(t)", all(best[t] <= float(M(Fr(t).limit_denominator(1000))) * (1 + 1e-12) for t in tt),
      " ".join("t=%.3f: %.10f vs %.10f" % (t, best[t], float(M(Fr(t).limit_denominator(1000)))) for t in tt))
# projected ascent over continuous Lipschitz f (convex objective; should still not exceed M)
worst = 0.0
for _ in range(300):
    t = float(rng.choice(tt))
    f = rng.uniform(-2, 2, 16)
    for it in range(200):
        g = np.log(t) * (np.sum(t ** (f[:, None] - f[None, :]), 1) - np.sum(t ** (f[None, :] - f[:, None]), 0))
        f = f + 0.05 * g
        for _ in range(30):  # crude projection: clip violated pairs
            D_ = f[:, None] - f[None, :] - dist
            i, j = np.unravel_index(np.argmax(D_), D_.shape)
            if D_[i, j] <= 1e-12: break
            f[i] -= D_[i, j] / 2; f[j] += D_[i, j] / 2
    if np.all(f[:, None] - f[None, :] <= dist + 1e-9):
        worst = max(worst, float(np.sum(t ** (f[:, None] - f[None, :]))) / 256 / float(M(Fr(t).limit_denominator(1000))))
check("projected ascent never exceeds M(t)", worst <= 1 + 1e-9, "max ratio %.12f" % worst)
# tensorization sanity, N = 2: random admissible (U, V) via random Lipschitz f on E^2
E2 = [(a, b) for a in range(16) for b in range(16)]
d2 = np.array([[dist[a, c] + dist[b, d] for (c, d) in E2] for (a, b) in E2])
worst2 = 0.0
for _ in range(200):
    t = float(rng.choice(tt))
    # f(x) = min_y (d(x,y) - g(y)) is 1-Lipschitz; then U = t^f * r1, V = t^{-f} * r2
    gy = rng.uniform(0, 8, 256) * (rng.random(256) < 0.3)
    f = np.min(d2 - gy[None, :], axis=1)
    U = t ** f * rng.uniform(0.5, 1, 256); V = t ** (-f) * rng.uniform(0.5, 1, 256)
    assert np.all(U[:, None] * V[None, :] <= t ** d2 * (1 + 1e-12))
    worst2 = max(worst2, U.mean() * V.mean() / float(M(Fr(t).limit_denominator(1000))) ** 2)
check("N=2 random admissible pairs: E U E V <= M(t)^2", worst2 <= 1, "max ratio %.6f" % worst2)
# the final bound at t = 5/3 equals 2^{-2h(1-H(3/8))} (1-4^-10)^{h/5}, per h in log2:
t = iv.mpf(5) / 3
lhs = (iv.log(iv.mpf(13981) / 10125) - iv.mpf(5) / 4 * iv.log(t)) / iv.log(2) / 5   # (N/2 = h/5) * log2(M/t^{5/4}) per h
H38 = -(iv.mpf(3) / 8 * iv.log(iv.mpf(3) / 8) + iv.mpf(5) / 8 * iv.log(iv.mpf(5) / 8)) / iv.log(2)
rhs = -2 * (1 - H38) + iv.log(1 - iv.mpf(4) ** -10) / iv.log(2) / 5
check("t=5/3 bound = 2^{-2h(1-H(3/8))}(1-4^-10)^{h/5} (log2 per h)", abs(mp.mpf((lhs - rhs).a)) < 1e-40 and abs(mp.mpf((lhs - rhs).b)) < 1e-40)
loss = -mp.log(1 - mpf(4) ** -10, 2) / 5
check("loss at 5/3 = 2.75e-7 bits per h", abs(loss - mpf('2.752e-7')) < mpf('1e-10'), mp.nstr(loss, 6))
# sharp rate: t* with mu+ - mu- = 5/4
def mus(t):
    Z = lambda s: sum(s ** wt(w) for w in E)
    mp_ = sum(wt(w) * t ** wt(w) for w in E) / Z(t); mm = sum(wt(w) * t ** (-wt(w)) for w in E) / Z(1 / t)
    return mp_, mm
diff53 = (lambda m: m[0] - m[1])(mus(Fr(5, 3)))
check("mu+ - mu- at t=5/3 = 17476/13981 < 5/4", diff53 == Fr(17476, 13981) and diff53 < Fr(5, 4))
ts = findroot(lambda t: (lambda m: m[0] - m[1])(mus(t)) - mpf(5) / 4, mpf(5) / 3)
def H(ps): return -sum(p * log(p, 2) for p in ps if p > 0)
def tilt(t):
    Z = sum(t ** wt(w) for w in E); return [t ** wt(w) / Z for w in E]
Ms = ((1 + ts) * (1 + 1 / ts) / 4) ** 5 * (1 - ((ts - 1) / (ts + 1)) ** 10)
opt = (log(Ms, 2) - mpf(5) / 4 * log(ts, 2)) / 5               # log2 density per h, optimal
constr = ((H(tilt(ts)) + H(tilt(1 / ts))) / 2 - 4) * 2 / 5     # construction per h (N = 2h/5 copies)
bench = -2 * (1 - (-(mpf(3) / 8) * log(mpf(3) / 8, 2) - mpf(5) / 8 * log(mpf(5) / 8, 2)))
print("t* = %s ; optimal log2 density/h = %s ; construction = %s ; benchmark = %s ; loss vs benchmark = %s bits/h" %
      (mp.nstr(ts, 15), mp.nstr(opt, 15), mp.nstr(constr, 15), mp.nstr(bench, 15), mp.nstr(bench - opt, 6)))
check("construction rate = upper bound at t*", abs(opt - constr) < mpf('1e-30'))
check("loss at t* >= loss at 5/3", bench - opt >= loss - mpf('1e-30'))
# surjectivity of the 2+3 and 3+2 splits: E restricted to any 2 or 3 coordinates is onto
onto = all(len({tuple((w >> i) & 1 for i in S) for w in E}) == 2 ** len(S)
           for r in (2, 3) for S in itertools.combinations(range(5), r))
check("projections of E onto any 2 or 3 coordinates are onto", onto)
print("ALL PASS" if not FAIL else "FAILURES: %d" % len(FAIL))
sys.exit(0 if not FAIL else 1)
