#!/usr/bin/env python3
# Side project 244: exact checks of the numerical inequalities in pjscruggs
# 20353983 (B), 20354035 (C) and 20354148 (D).
# Every quantity is sum_j c_j*log2(a_j) with rational c_j, a_j. The sign is decided
# exactly: collect exponents per prime, clear denominators, compare integer powers.
from fractions import Fraction as F
from math import lcm
import mpmath as mp

mp.mp.dps = 40


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


class L:
    """Formal sum of C_p*log2(p) over primes p, rational C_p."""

    def __init__(self, d=None):
        self.d = {p: c for p, c in (d or {}).items() if c != 0}

    def __add__(self, o):
        d = dict(self.d)
        for p, c in o.d.items():
            d[p] = d.get(p, 0) + c
        return L(d)

    def __neg__(self):
        return L({p: -c for p, c in self.d.items()})

    def __sub__(self, o):
        return self + (-o)

    def scale(self, c):
        return L({p: F(c) * v for p, v in self.d.items()})

    def value(self):
        return mp.fsum(mp.mpf(c.numerator) / c.denominator * mp.log(p, 2) for p, c in self.d.items())

    def sign(self):
        """Exact sign of sum C_p log2 p via integer power comparison."""
        if not self.d:
            return 0
        den = 1
        for c in self.d.values():
            den = lcm(den, F(c).denominator)
        num_side, den_side = 1, 1
        for p, c in self.d.items():
            e = F(c) * den
            assert e.denominator == 1
            e = int(e)
            if e > 0:
                num_side *= p ** e
            else:
                den_side *= p ** (-e)
        return (num_side > den_side) - (num_side < den_side)


def lg(x):
    x = F(x)
    assert x > 0
    d = {}
    for p, e in factor(x.numerator).items():
        d[p] = d.get(p, 0) + e
    for p, e in factor(x.denominator).items():
        d[p] = d.get(p, 0) - e
    return L({p: F(e) for p, e in d.items()})


def const(c):
    return L({2: F(c)})


def xlogx(x):
    x = F(x)
    return L() if x == 0 else lg(x).scale(x)


def H(x):
    return -(xlogx(x) + xlogx(1 - x))


def rHpr(r, p):
    """r*H2(p/r) = -p log p - (r-p) log(r-p) + r log r."""
    r, p = F(r), F(p)
    assert 0 <= p <= r
    return -xlogx(p) - xlogx(r - p) + xlogx(r)


FAILS = []


def check(name, expr, rel, thr):
    """expr (an L) compared with the number thr, exactly."""
    s = (expr - const(thr)).sign()
    ok = (s < 0) if rel == '<' else (s > 0)
    v = expr.value()
    print(f"{'PASS' if ok else 'FAIL'}  {name}: {mp.nstr(v, 12)} {rel} {float(thr)}")
    if not ok:
        FAILS.append(name)
    return v


def check_rat(name, val, rel, thr):
    val, thr = F(val), F(thr)
    ok = val < thr if rel == '<' else val > thr
    print(f"{'PASS' if ok else 'FAIL'}  {name}: {float(val):.10f} {rel} {float(thr)}  (rational, exact)")
    if not ok:
        FAILS.append(name)


Fd = lambda s: F(s)  # decimal strings -> exact rationals


def gB(r, p, with_b):
    """Relative layer-cost exponent of 20353983/20354035 per block."""
    r, p = F(r), F(p)
    e = const(r) + H(p) - rHpr(r, p) - const(p) - lg(F(11, 8))
    if with_b:
        e = e + lg(F(3, 4)).scale(1 - p) + lg(F(3, 2)).scale(1 - r)
    return e


def eD(r, x, a, n, with_n):
    """Relative layer-cost exponent of 20354148 (remaining counts)."""
    r, x, a, n = map(F, (r, x, a, n))
    e = const(r) + H(x) - rHpr(r, x) + lg(a).scale(x) - lg(n + a)
    if with_n:
        e = e + lg(n).scale(1 - x)
    return e


print("== B: 20353983 ==")
check("A^k error rate H2(.73)+.73+.27log2(3) < 2", H(Fd('.73')) + const(Fd('.73')) + lg(3).scale(Fd('.27')), '<', 2)
check("B test: log2(4/3) < .41504", lg(F(4, 3)), '<', Fd('.41504'))
check_rat("degree 1.73(.1887)+.83008(.8113) < 1", Fd('1.73') * Fd('.1887') + Fd('.83008') * Fd('.8113'), '<', 1)
check_rat("degree 2(.1)+.83008(.9) < 1", 2 * Fd('.1') + Fd('.83008') * Fd('.9'), '<', 1)
check_rat("degree 1.73(.577) < 1", Fd('1.73') * Fd('.577'), '<', 1)
check_rat("tail: .75/4 < .1887", Fd('.75') / 4, '<', Fd('.1887'))
check("first test p=.1887 at r=.75 < -.00022", gB('.75', '.1887', True), '<', Fd('-.00022'))
check("first test p=.1887 at r=.78 < -.00003", gB('.78', '.1887', True), '<', Fd('-.00003'))
check("second test p=.577 at r=.90 < -.00118", gB('.90', '.577', False), '<', Fd('-.00118'))
check("second test p=.577 at r=1 < -.036", gB('1', '.577', False), '<', Fd('-.036'))
check("split: first test at .888 < .0048", gB('.888', '.1887', True), '<', Fd('.0048'))
check("split: second test at .888 < .0048", gB('.888', '.577', False), '<', Fd('.0048'))
check("split: first test at .75 < .0048", gB('.75', '.1887', True), '<', Fd('.0048'))
check("split: second test at 1 < .0048", gB('1', '.577', False), '<', Fd('.0048'))
print("-- improvement route (degree price 1.675k)")
check_rat("degree 1.675(.201)+.83008(.799) < 1", Fd('1.675') * Fd('.201') + Fd('.83008') * Fd('.799'), '<', 1)
check_rat("degree 1.675(.597) < 1", Fd('1.675') * Fd('.597'), '<', 1)
check_rat("tail: .75/4 < .201", Fd('.75') / 4, '<', Fd('.201'))
check("p=.201 at .75 < -.00081", gB('.75', '.201', True), '<', Fd('-.00081'))
check("p=.201 at .879 < -.00016", gB('.879', '.201', True), '<', Fd('-.00016'))
check("p=.597 at .879 < -.00048", gB('.879', '.597', False), '<', Fd('-.00048'))
check("p=.597 at 1 < -.056", gB('1', '.597', False), '<', Fd('-.056'))
print("-- coefficient selection: f(eta)=H2(eta)+eta+(1-eta)log2 3")
fe = lambda eta: H(F(eta)) + const(F(eta)) + lg(3).scale(1 - F(eta))
check("f(.729) > 2", fe('.729'), '>', 2)
check("f(.5) > 2", fe('.5'), '>', 2)
check("f(.49) > 2 (floor slack below 1/2)", fe('.49'), '>', 2)
check("f(.73) < 2 (threshold lies in (.729,.73))", fe('.73'), '<', 2)


def bisect(fun, lo, hi, it=60):
    flo = fun(lo)
    for _ in range(it):
        mid = (lo + hi) / 2
        if (fun(mid) < 0) == (flo < 0):
            lo = mid
        else:
            hi = mid
    return lo


fn = lambda t: float(fe(F(t).limit_denominator(10 ** 12)).value()) - 2
print("   f = 2 at eta ~", round(bisect(fn, 0.729, 0.73, 40), 6))
z1 = bisect(lambda r: float(gB(F(r).limit_denominator(10 ** 9), '.1887', True).value()), 0.75, 0.85, 40)
z2 = bisect(lambda r: float(gB(F(r).limit_denominator(10 ** 9), '.577', False).value()), 0.80, 0.90, 40)
print("   first test exponent = 0 at r ~", round(z1, 5), "; second test = 0 at r ~", round(z2, 5))

print("== C: 20354035 ==")
check("log2(3/2) < .6", lg(F(3, 2)), '<', Fd('.6'))
check("(mine) failure rate log2(5/4) < .6", lg(F(5, 4)), '<', Fd('.6'))
check_rat("degree .2+.83008(.9) < 1", Fd('.2') + Fd('.83008') * Fd('.9'), '<', 1)
check_rat("degree 1.6(.22)+.83008(.78) < 1", Fd('1.6') * Fd('.22') + Fd('.83008') * Fd('.78'), '<', 1)
check_rat("tail: .8/4 < .22", Fd('.8') / 4, '<', Fd('.22'))
check("p=.22 at r=.8 < -.003", gB('.8', '.22', True), '<', Fd('-.003'))
check("p=.22 at r=1 < -.003", gB('1', '.22', True), '<', Fd('-.003'))
for rr in ['.85', '.9', '.95']:
    check(f"(mine) p=.22 at r={rr} < -.003 (convexity sanity)", gB(rr, '.22', True), '<', Fd('-.003'))
print("   (mine) rates per block: A test .6-log2(3/2) =", mp.nstr(mp.mpf('0.6') - mp.log(1.5, 2), 8),
      "; B test .41504-log2(4/3) =", mp.nstr(mp.mpf('0.41504') - mp.log(mp.mpf(4) / 3, 2), 8))
KL = lambda q, p: q * mp.log(q / p, 2) + (1 - q) * mp.log((1 - q) / (1 - p), 2)
print("   (mine) tail rate for r<=.8: .8*D(.275||.25) =", mp.nstr(mp.mpf('0.8') * KL(mp.mpf('0.275'), mp.mpf('0.25')), 8), "bits/block")
print("   (mine) tail rate in B post for r<=.75: .75*D(.1887/.75||.25) =",
      mp.nstr(mp.mpf('0.75') * KL(mp.mpf('0.1887') / mp.mpf('0.75'), mp.mpf('0.25')), 8))
# (mine) the degree slack lets the B test use more parity checks: c with 1.6(.22)+2c(.78) <= 1
cmax = (1 - Fd('1.6') * Fd('.22')) / (2 * Fd('.78'))
print("   (mine) max parity-check rate within the degree budget:", float(cmax))
check_rat("(mine) degree 1.6(.22)+2(.4153)(.78) < 1", Fd('1.6') * Fd('.22') + 2 * Fd('.4153') * Fd('.78'), '<', 1)

print("== D: 20354148 ==")
prices = {2: Fd('.831'), 3: Fd('.579'), 4: Fd('.373')}
for c, P in prices.items():
    check(f"P({c})={float(P)} > c*log2(1/(1-2^-c))", lg(F(2 ** c, 2 ** c - 1)).scale(c), '<', P)
check("N price at c=5: 5*log2(32/31) < .24", lg(F(32, 31)).scale(5), '<', Fd('.24'))
# monotonicity: c*log2(1/(1-2^-c)) is decreasing for c>=2; exact check up to 64, and the
# bound -ln(1-x) <= x/(1-x) gives <= c/((2^c-1) ln 2), decreasing, for the tail.
prev = None
mono = True
for c in range(2, 65):
    v = lg(F(2 ** c, 2 ** c - 1)).scale(c)
    if prev is not None and (v - prev).sign() >= 0:
        mono = False
    prev = v
print(f"{'PASS' if mono else 'FAIL'}  c*log2(1/(1-2^-c)) strictly decreasing for 2<=c<=64 (exact)")
if not mono:
    FAILS.append("monotonicity")
tail_ok = all(F(c, 2 ** c - 1) * F(1000, 693) < F(24, 100) for c in range(5, 200))
print(f"{'PASS' if tail_ok else 'FAIL'}  c/((2^c-1)ln2) < .24 for 5<=c<200 (ln2 > .693)")
check_rat("disjoint k>=5: 1+2(.373) < 2", 1 + 2 * Fd('.373'), '<', 2)
check_rat("disjoint k>=5: .831+2(.579) < 2", Fd('.831') + 2 * Fd('.579'), '<', 2)
check_rat("overlap k>=5: .24+2(.831) < 2", Fd('.24') + 2 * Fd('.831'), '<', 2)
check_rat("(mine) overlap k>=5 with hyperplane: .24+1+.579 < 2", Fd('.24') + 1 + Fd('.579'), '<', 2)
check_rat("overlap k=4: .373+.831+.579 < 2", Fd('.373') + Fd('.831') + Fd('.579'), '<', 2)
check_rat("remaining k=3: 2(.295)+.705(.579) < 1", 2 * Fd('.295') + Fd('.705') * Fd('.579'), '<', 1)
check_rat("remaining k=4: 2(.385)+.615(.373) < 1", 2 * Fd('.385') + Fd('.615') * Fd('.373'), '<', 1)
check_rat("k=3: r0=.58 < 2p=.59", Fd('.58'), '<', 2 * Fd('.295'))
check_rat("k=4: r0=.76 < 2p=.77", Fd('.76'), '<', 2 * Fd('.385'))
for (k, a, n, p, r0, r1, thr) in [(3, F(1, 4), F(7, 8), '.295', '.58', '.65', '-.016'),
                                    (4, F(1, 2), F(15, 16), '.385', '.76', '.836', '-.0002')]:
    check_rat(f"k={k}: x > a/(n+a) for x=p (monotone in a)", Fd(p), '>', a / (n + a))
    check(f"k={k} x=p at r0={r0} < {thr}", eD(r0, p, a, n, True), '<', Fd(thr))
    check(f"k={k} x=p at r1={r1} < {thr}", eD(r1, p, a, n, True), '<', Fd(thr))
    check(f"k={k} x=1/2 at r1={r1} < {thr}", eD(r1, F(1, 2), a, n, False), '<', Fd(thr))
    check(f"k={k} x=1/2 at r=1 < {thr}", eD(1, F(1, 2), a, n, False), '<', Fd(thr))
for a in [F(1, 16), F(1, 8), F(1, 4), F(1, 2), F(3, 4), F(15, 16)]:
    check(f"missing zero: log2(2 sqrt(a)/(1+a)) < 0 at a={a}", const(1) + lg(a).scale(F(1, 2)) - lg(1 + a), '<', 0)

print()
print("FAILED:", FAILS if FAILS else "none")
