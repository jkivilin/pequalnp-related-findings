# Side project 243: thin numerical constants, with rigorous interval enclosures
# (mpmath.iv) or exact rationals (fractions). Self-contained.
from fractions import Fraction as Fr
from mpmath import iv, mp
import itertools, sys

iv.dps = 60
mp.dps = 60
OK = True
def check(name, cond, detail=""):
    global OK
    OK = OK and bool(cond)
    print(("PASS " if cond else "FAIL ") + name + ("  " + detail if detail else ""))

def I(s):  # tight interval enclosing a decimal string
    return iv.mpf(s)

LN2 = iv.log(2)
def H2(x):
    return -(x * iv.log(x) + (1 - x) * iv.log(1 - x)) / LN2
def Hdist(ps):
    return -sum(q * iv.log(q) for q in ps) / LN2
def lo(x): return x.a
def hi(x): return x.b
def show(x): return "[%s, %s]" % (mp.nstr(mp.mpf(x.a), 15), mp.nstr(mp.mpf(x.b), 15))

print("== 20353597 constants ==")
p, dl, al = I('0.0998'), I('0.07085'), I('0.0017')
C = (1 - H2(I('0.5') - p)) / 2
D = 1 - H2(I('0.5') - dl)
print("C =", show(C), " D =", show(D))
print("69C =", show(69 * C), " 69D =", show(69 * D))
check("69C < .99818", hi(69 * C) < I('0.99818').a)
check("69D > 1.00275", lo(69 * D) > I('1.00275').b)
# margins
print("   margin .99818-69C =", mp.nstr(mp.mpf((I('0.99818') - 69 * C).a), 6),
      " 69D-1.00275 =", mp.nstr(mp.mpf((69 * D - I('1.00275')).a), 6))
# smallest r with r*D > 1 and largest r with r*C < 1 (does any other r work?)
rs = [r for r in range(1, 200) if hi(r * C) < 1 and lo(r * D) > 1]
print("   all r <= 200 with rC < 1 < rD:", rs)

pf, df, af = Fr(998, 10000), Fr(7085, 100000), Fr(17, 10000)
gap = pf * (pf + 2 * af) - 2 * df * (df + af)
check("p(p+2a)-2d(d+a) = 1.9025e-5 exactly", gap == Fr(19025, 10**9), str(gap))
lhs = al * iv.log(iv.e * (dl + al) / al)
rhs = dl ** 2 / (I('0.5') + dl)
print("alpha*ln(e(d+a)/a) =", show(lhs), " d^2/(1/2+d) =", show(rhs))
check("alpha ln(e(delta+alpha)/alpha) < .008082", hi(lhs) < I('0.008082').a)
check("delta^2/(1/2+delta) > .008793", lo(rhs) > I('0.008793').b)
check("limiting weight-comparison ratio < 1", hi(lhs / rhs) < 1, "ratio=" + show(lhs / rhs))
# the leading-order degree margin d - j*: lambda'(j) ~ 2(p+alpha) h
print("   d - j* ~ gap/(2(p+alpha)) * h =", float(gap / (2 * (pf + af))), "* h")

print("== 20353622 constants ==")
A = [I('0.48'), I('0.185'), I('0.185'), I('0.15')]
B = [I('0.34'), I('0.28'), I('0.28'), I('0.10')]
check("A, B are distributions", all(abs(sum(map(Fr, s)) - 1) == 0 for s in
      (['0.48', '0.185', '0.185', '0.15'], ['0.34', '0.28', '0.28', '0.10'])))
S = (1 + H2(I('0.275'))) / 4 + (Hdist(A) + Hdist(B)) / 8 + H2(I('0.405')) / 2
bench = 2 * H2(I('0.375')) - I('0.5')
print("log-size/h =", show(S), " benchmark 2H(3/8)-1/2 =", show(bench))
check("log-size = 1.41270599...", lo(S) > I('1.41270599').a and hi(S) < I('1.41270600').b)
check("benchmark = 1.40887 (5 digits)", abs(mp.mpf(bench.a) - mp.mpf('1.40887')) < 5e-6)
check("log-size > benchmark", lo(S) > hi(bench), "excess=" + show(S - bench))
# exact worst-case distances per group (fractions of h)
syms = [(0, 0), (0, 1), (1, 0), (1, 1)]
Af = [Fr('0.48'), Fr('0.185'), Fr('0.185'), Fr('0.15')]
Bf = [Fr('0.34'), Fr('0.28'), Fr('0.28'), Fr('0.10')]
bar = lambda t: [t[3], t[2], t[1], t[0]]  # complement both input bits
wt = lambda t: sum(q * (s[0] + s[1]) for q, s in zip(t, syms))
par = lambda t: t[1] + t[2]
def upsets_ok(lowt, hight):
    # Strassen: a coupling with row <= column bitwise exists iff lowt(U) <= hight(U)
    # for every up-set U of {0,1}^2
    ups = [{3}, {1, 3}, {2, 3}, {1, 2, 3}, {0, 1, 2, 3}]
    return all(sum(lowt[i] for i in U) <= sum(hight[i] for i in U) for U in ups)
g2x = wt(bar(Bf)) - wt(Af); g3x = wt(bar(Af)) - wt(Bf)
g2y = par(bar(Bf)) - par(Af); g3y = par(Bf) - par(bar(Af))
print("group 2: x weight diff", g2x, " parity diff", g2y, "; group 3:", g3x, g3y)
check("group 2/3 x lower bound .57 is attained (monotone coupling exists)",
      upsets_ok(Af, bar(Bf)) and upsets_ok(Bf, bar(Af)) and g2x == g3x == Fr('0.57'))
check("group 2/3 parity difference .19", g2y == g3y == Fr('0.19'))
xmin = Fr('0.45') / 4 + g2x / 8 + g3x / 8
ymin = Fr('0.45') / 4 + g2y / 8 + g3y / 8 + (Fr('0.595') - Fr('0.405')) / 2
check("worst-case x distance = .255h > h/4", xmin == Fr('0.255') and xmin > Fr(1, 4))
check("worst-case y distance = .255h > h/4", ymin == Fr('0.255') and ymin > Fr(1, 4))
# exhaustive check of the per-triple facts: parity mismatch <=> x differs in exactly one input bit
pm = all(((u ^ v) != (u2 ^ v2)) == (((u != u2) + (v != v2)) == 1)
         for u, v, u2, v2 in itertools.product((0, 1), repeat=4))
check("parity mismatch <=> exactly one input bit differs", pm)

print("== 20353607 syndrome factors ==")
import sympy as sp
th, pp = sp.symbols('theta p')
P1 = sum(sp.Mul(*[th if b else 1 - th for b in bits]) for bits in itertools.product((0, 1), repeat=3) if sum(bits) % 2 == 1)
P1p = sp.simplify(P1.subs(th, (1 - pp) / 2))
check("P[syndrome bit = 1] = (1-p^3)/2", sp.simplify(P1p - (1 - pp**3) / 2) == 0, str(sp.factor(P1p)))
check("product of the two syndrome factors = (1-p^6)/4", sp.simplify(P1p * (1 - P1p) - (1 - pp**6) / 4) == 0)

print("ALL PASS" if OK else "SOME FAIL")
sys.exit(0 if OK else 1)
