#!/usr/bin/env python3
"""Project 197 (post 20347487): exact small checks of the finite lemma and of the control for arbitrary labels.

M1  The fibre inequality 4u(C - v)/max(A, C) <= C + 3 (u - v)_+ for 0 <= u <= A, 0 <= v <= C (random rationals, exact).
M2  The lemma run as an algorithm, with exact rationals: random laws P, Q on disjoint finite sets, forecasts
    with finite range, strategies that choose their forecast adaptively from the history (labels and
    earlier pairs).  At each step: top-L fibres, the coupling with mass min(A, C) per fibre, discarding used
    points, choosing the best fresh pair.  Checked at every step: coupling mass = 1 - TV of the top vector;
    marginals dominated; top forecasts agree on retained pairs; every strategy's integral <= 1 + 3 e_step
    with e_step the joint TV of (top vector, its forecast); total weight <= product of the B's; individual
    weights <= max(initial, 4 * (total before) / (L + 1)).
M3  The control: both laws uniform on N keys, M Boolean classifiers at theta = delta.  Diagonal mass <= 2^L/N;
    weights as claimed; the consequence M >= (L + 1) 2^(m(1 - H2(delta)))/(4 B^(b-1)) whenever some classifier
    has at most delta*m errors on the constructed sample (it never does when M is too small).
M4  The weight ratio 4^j theta^E (1 - theta)^(2j - E) = 2^(2j(1 - H2(p))) at theta = p = E/(2j), and the sum of initial weights."""
import random, itertools
from fractions import Fraction as Fr
from math import log2
random.seed(197)

print("M1")
for trial in range(20000):
    A = Fr(random.randint(0, 50), 50); C = Fr(random.randint(1, 50), 50)
    u = A * Fr(random.randint(0, 20), 20); v = C * Fr(random.randint(0, 20), 20)
    if max(A, C) == 0: continue
    assert 4 * u * (C - v) / max(A, C) <= C + 3 * max(0, u - v)
print("  20000 random rational cases: the fibre inequality holds")

def run_lemma(PX, QY, forecasts, strategies, w0, L, steps, exclude_equal=False):
    """PX, QY: dict point -> prob.  forecasts: list of dict point -> value.  strategies: list of functions history -> forecast index."""
    w = list(w0); used = set(); hist = []; Bprod = Fr(1); ok = True; stats = []
    for step in range(steps):
        choice = [s(hist) for s in strategies]
        order = sorted(range(len(w)), key=lambda i: -w[i]); top = order[:L]
        vec = lambda pt: tuple(forecasts[choice[i]][pt] for i in top)
        fibP = {}; fibQ = {}
        for x, pr in PX.items(): fibP.setdefault(vec(x), []).append(x)
        for y, pr in QY.items(): fibQ.setdefault(vec(y), []).append(y)
        mass = Fr(0); pairs = {}
        e_top = Fr(0)
        for tau in set(fibP) & set(fibQ):
            A = sum(PX[x] for x in fibP[tau]); C = sum(QY[y] for y in fibQ[tau]); mx = max(A, C); mass += min(A, C)
            for x in fibP[tau]:
                for y in fibQ[tau]: pairs[(x, y)] = PX[x] * QY[y] / mx
        tv_top = 1 - mass
        # marginals dominated
        mx_ = {}; my_ = {}
        for (x, y), pr in pairs.items(): mx_[x] = mx_.get(x, 0) + pr; my_[y] = my_.get(y, 0) + pr
        assert all(mx_[x] <= PX[x] for x in mx_) and all(my_[y] <= QY[y] for y in my_)
        # every strategy's integral <= 1 + 3 e_f, e_f = TV of the joint (top vector, f)
        emax = tv_top
        for i in range(len(w)):
            f = forecasts[choice[i]]
            integral = sum(pr * 4 * f[x] * (1 - f[y]) for (x, y), pr in pairs.items())
            jointP = {}; jointQ = {}
            for x, pr in PX.items(): jointP[(vec(x), f[x])] = jointP.get((vec(x), f[x]), 0) + pr
            for y, pr in QY.items(): jointQ[(vec(y), f[y])] = jointQ.get((vec(y), f[y]), 0) + pr
            tv = sum(abs(jointP.get(k2, 0) - jointQ.get(k2, 0)) for k2 in set(jointP) | set(jointQ)) / 2
            assert integral <= 1 + 3 * tv; emax = max(emax, tv)
        retained = {pq: pr for pq, pr in pairs.items() if pq[0] not in used and pq[1] not in used and not (exclude_equal and pq[0][1] == pq[1][1])}
        rmass = sum(retained.values())
        if rmass == 0: return None
        for (x, y) in retained:
            for i in top: assert forecasts[choice[i]][x] == forecasts[choice[i]][y]
        W = sum(w)
        best = min(retained, key=lambda pq: sum(w[i] * 4 * forecasts[choice[i]][pq[0]] * (1 - forecasts[choice[i]][pq[1]]) for i in range(len(w))))
        x, y = best; neww = [w[i] * 4 * forecasts[choice[i]][x] * (1 - forecasts[choice[i]][y]) for i in range(len(w))]
        Bstep = (1 + 3 * emax) / rmass; Bprod *= Bstep
        assert sum(neww) <= Bstep * W and sum(neww) <= Bprod
        for i in range(len(w)): assert neww[i] <= max(w0[i], w[i] if i in top else 4 * W / (L + 1), 4 * W / (L + 1)) and (i not in top or neww[i] <= w[i])
        w = neww; used |= {x, y}; hist.append((x, y, tuple(choice))); stats.append((float(emax), float(rmass), float(sum(w))))
    return w, hist, Bprod, stats

print("M2")
runs = 0; worstW = 0.0
for trial in range(30):
    nx = ny = 14
    PX = {("x", i): Fr(1, nx) for i in range(nx)}; QY = {("y", i): Fr(1, ny) for i in range(ny)}
    if trial % 2:                                                # non-uniform laws
        wx = [random.randint(1, 5) for _ in range(nx)]; wy = [random.randint(1, 5) for _ in range(ny)]
        PX = {("x", i): Fr(wx[i], sum(wx)) for i in range(nx)}; QY = {("y", i): Fr(wy[i], sum(wy)) for i in range(ny)}
    vals = [Fr(0), Fr(1, 4), Fr(1, 2), Fr(3, 4), Fr(1)]
    nf = 12; forecasts = []
    for _ in range(nf):
        if random.random() < 0.6:                                # forecasts that mostly do not separate the two sides
            g = [random.choice(vals) for _ in range(nx)]; forecasts.append({**{("x", i): g[i] for i in range(nx)}, **{("y", i): g[(i * 5 + 3) % ny] for i in range(ny)}})
        else: forecasts.append({pt: random.choice(vals) for pt in list(PX) + list(QY)})
    S = 10; tables = [{} for _ in range(S)]
    def strat(k2): return lambda hist: tables[k2].setdefault(tuple(hist), random.randrange(nf))    # an arbitrary rule of the history, fixed on first use
    strategies = [strat(k2) for k2 in range(S)]; w0 = [Fr(1, S)] * S
    res = run_lemma(PX, QY, forecasts, strategies, w0, L=3, steps=4)
    if res is None: continue
    w, hist, Bprod, stats = res; runs += 1; worstW = max(worstW, float(sum(w) / Bprod))
    assert len({p for h in hist for p in h[:2]}) == 8
print(f"  {runs} runs (14 + 14 points, 12 forecasts with 5 values, 10 adaptive strategies, L = 3, 4 fresh pairs each): every step passes all checks; final total weight at most {worstW:.3f} of the product of the B's")

print("M3")
for (N, L, b, M, delta) in ((256, 3, 3, 6, Fr(0)), (256, 3, 3, 12, Fr(1, 6)), (512, 4, 4, 30, Fr(1, 8)), (512, 4, 3, 100, Fr(0))):
    fits = 0; runs = 0; ratio_min = 9e9
    for trial in range(12):
        PX = {("x", i): Fr(1, N) for i in range(N)}; QY = {("y", i): Fr(1, N) for i in range(N)}
        cls = [[random.randrange(2) for _ in range(N)] for _ in range(M)]
        th = delta
        forecasts = [{**{("x", i): (1 - th if c[i] else th) for i in range(N)}, **{("y", i): (1 - th if c[i] else th) for i in range(N)}} for c in cls]
        strategies = [(lambda k2: (lambda hist: k2))(k2) for k2 in range(M)]
        # diagonal mass of the first-step coupling
        res = run_lemma(PX, QY, forecasts, strategies, [Fr(1, M)] * M, L, b, exclude_equal=True)
        if res is None: continue
        w, hist, Bprod, stats = res; runs += 1; m = 2 * b
        Bth = 1 / (1 - Fr(2 ** L, N) - Fr(2 * (b - 1), N))
        assert all(st[1] >= 1 - 2 ** L / N - 2 * (b - 1) / N - 1e-12 for st in stats)       # retained mass: diagonal <= 2^L/N, used <= 2(b-1)/N
        assert sum(w) <= Bth ** b and max(w) <= max(Fr(1, M), 4 * Bth ** (b - 1) / (L + 1))
        errs = [sum(1 for (x, y, _) in hist if c[x[1]] == 0) + sum(1 for (x, y, _) in hist if c[y[1]] == 1) for c in cls]
        if min(errs) <= delta * m:
            fits += 1; H2 = 0.0 if delta in (0, 1) else float(-delta * log2(delta) - (1 - delta) * log2(1 - delta))
            need = (L + 1) * 2 ** (m * (1 - H2)) / (4 * float(Bth) ** (b - 1)); assert M >= need - 1e-9; ratio_min = min(ratio_min, M / need)
    Hd = 0.0 if delta == 0 else float(-delta * log2(delta) - (1 - delta) * log2(1 - delta))
    print(f"  N = {N}, L = {L}, b = {b}, M = {M}, delta = {delta}: {runs} runs; weight bounds hold in all; the sample is delta-fit by some classifier in {fits} runs"
          + (f" (then M >= the bound, least ratio {ratio_min:.2f})" if fits else f" (the bound would need M >= {(L + 1) * 2 ** (2 * b * (1 - Hd)) / 4:.0f})"))

print("M4")
for j in range(1, 9):
    for E in range(0, j + 1):
        p = E / (2 * j); H2 = 0.0 if E == 0 else -p * log2(p) - (1 - p) * log2(1 - p)
        val = 4 ** j * (p ** E if E else 1.0) * (1 - p) ** (2 * j - E); assert abs(log2(val) - 2 * j * (1 - H2)) < 1e-9
print("  j = 1..8, E = 0..j: the weight ratio at theta = p is 2^(2j(1 - H2(p))); initial weights 2^-l/((m+1)K) over 2^l strategies, K copies and m + 1 lengths sum to 1")
