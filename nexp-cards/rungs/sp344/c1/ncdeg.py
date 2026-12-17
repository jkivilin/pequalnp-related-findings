# Check: nonclassical degree of x_S/2^K (mod 1) on F2^n equals |S|+K-1 (small cases),
# and the pointwise bound |w^Q - e(a*Q_Z/2^K)| <= 2*pi*|Q_Z|*|1/3 - a/2^K| for random Q.
from fractions import Fraction as Fr
import itertools, random, cmath, math
def deriv(f, h, n):
    return {x: (f[x ^ h] - f[x]) % 1 for x in range(2**n)}
def degree(f, n, dmax=12):
    # smallest d with all (d+1)-fold derivatives zero; brute force over direction tuples
    fs = [f]
    for d in range(dmax+1):
        if all(all(v == 0 for v in g.values()) for g in fs):
            return d-1
        nxt = []
        seen = set()
        for g in fs:
            for h in range(1, 2**n):
                gg = deriv(g, h, n)
                key = tuple(sorted(gg.items()))
                if key not in seen:
                    seen.add(key); nxt.append(gg)
        fs = nxt
    return None
n = 4
ok = True
for s in range(0, 4):
    S = (1 << s) - 1
    for K in range(1, 5):
        f = {x: Fr(1 if (x & S) == S else 0, 2**K) for x in range(2**n)}
        d = degree(f, n)
        exp = s + K - 1 if s > 0 else 0
        print(f"|S|={s} K={K} degree={d} predicted={exp}")
        ok &= (d == exp)
print("degree check", ok)
random.seed(1)
w = cmath.exp(2j*math.pi/3)
worst = 0
for trial in range(200):
    n2, r = 6, 2
    mons = [S for S in range(2**n2) if bin(S).count('1') <= r]
    c = {S: random.randrange(3) for S in mons}
    K = random.randrange(4, 14); a = round(2**K/3)
    for x in range(2**n2):
        QZ = sum(c[S] for S in mons if (x & S) == S)
        lhs = abs(w**(QZ % 3) - cmath.exp(2j*math.pi*a*QZ/2**K))
        rhs = 2*math.pi*QZ*abs(Fr(1,3) - Fr(a, 2**K))
        worst = max(worst, lhs - float(rhs))
print("approx bound violated" if worst > 1e-12 else "approx bound holds", worst)
