# Degree bound of Lemma S evaluated exactly from its recursion (ratio 16, lemma's deltas):
#   D = V_J + sum_{j<J} min(ceil(2 Delta_j) - 1, V_j),  V_0 = R, V_j = min(R, ceil(R_j + delta_j) - 1),
# compared with the closed forms of Lemma S(i): 250 sqrt(kk R) + 380 kk (all even kk >= 2) and
# 105 sqrt(kk R) + 126 kk (kk >= 16). Also lists J and the additive part.
import math
from fractions import Fraction as Fr

def degree(p, kk, R):
    if R <= kk:
        return R, 0
    n = [p]; Rj = [Fr(R)]
    j = 0
    while True:
        j += 1
        n.append(-(-p // 16 ** j)); Rj.append(Fr(R * n[-1], p))
        if Rj[-1] <= kk:
            break
    J = j
    delta = [0.0] + [5 * math.sqrt(kk * Rj[i]) + 2 * kk for i in range(1, J + 1)]
    V = [R] + [min(R, math.ceil(Rj[i] + delta[i]) - 1) for i in range(1, J + 1)]
    D = V[J]
    for i in range(J):
        lam = n[i] / n[i + 1]
        Dl = delta[i] + lam * delta[i + 1]
        D += min(math.ceil(2 * Dl) - 1, V[i])
    return min(D, R), J

primes = [1009, 65537, 1000003, 2 ** 31 - 1, 1000000007, 999999999989, 2305843009213693951]
worst_a = worst_b = 0
rows = []
for p in primes:
    for kk in (2, 4, 8, 16, 40, 64, 120, 200):
        if kk > p: continue
        R = kk
        Rs = set()
        while R <= p:
            Rs.add(R); Rs.add(min(p, int(R * 1.7) + 1)); R = R * 4 + 3
        Rs.add(p)
        for R in sorted(Rs):
            D, J = degree(p, kk, R)
            s = math.sqrt(kk * R)
            a = D / (250 * s + 380 * kk)
            worst_a = max(worst_a, a)
            if kk >= 16:
                b = D / (105 * s + 126 * kk)
                worst_b = max(worst_b, b)
            rows.append((p, kk, R, J, D, D / s))
for r in rows[:: max(1, len(rows) // 40)]:
    print("p=%d kk=%d R=%d J=%d D=%d D/sqrt(kkR)=%.1f" % r)
print("rows:", len(rows))
print("max D / (250 sqrt(kk R) + 380 kk) =", round(worst_a, 4), "(must be <= 1)")
print("max D / (105 sqrt(kk R) + 126 kk), kk >= 16 =", round(worst_b, 4), "(must be <= 1)")
print("max D/sqrt(kk R) over rows with R >= 100 kk:", round(max(r[5] for r in rows if r[2] >= 100 * r[1]), 1))
