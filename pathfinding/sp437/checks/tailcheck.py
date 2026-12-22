# Toy check of Lemma T (kk-th moment tail) against EXACT kk-wise independent samples:
# h_rho(i) = sum_l rho_l i^l over F_p, rho uniform over ALL of F_p^kk; Y_i = [h_rho(i) < n] for i in X.
# Compares E[(sum Y - mu)^kk] with the bound (kk/2) (e mu kk/2 + kk^2/4)^(kk/2), and
# Pr[|sum Y - mu| >= delta] with (kk/2) 4^-kk for delta = 5 sqrt(kk mu_max) + 2 kk (mu_max = mu here),
# and reports the deviation t* at which the empirical tail first drops below 2^-(kk+1).
import itertools, math, random
from fractions import Fraction as Fr

def dist(p, kk, X, n):
    cnt = {}
    for rho in itertools.product(range(p), repeat=kk):
        w = 0
        for i in X:
            v = 0
            for r in reversed(rho):
                v = (v * i + r) % p
            w += v < n
        cnt[w] = cnt.get(w, 0) + 1
    return cnt

rng = random.Random(1)
print("p kk |X| n | mu | moment exact / bound | Pr[dev>=delta] (bound (kk/2)4^-kk) | min t with Pr[dev>=t]<=2^-(kk+1)")
worst = 0
for (p, kk) in [(17, 2), (31, 2), (61, 2), (17, 4), (13, 6)]:
    for m in sorted(set([kk, 2 * kk, p // 2, p])):
        X = rng.sample(range(p), m)
        for n in sorted(set([1, max(1, p // 16), p // 4, p // 2])):
            cnt = dist(p, kk, X, n)
            tot = sum(cnt.values())
            mu = Fr(m * n, p)
            mom = sum(c * (w - mu) ** kk for w, c in cnt.items()) / tot
            bnd = (kk / 2) * (math.e * float(mu) * kk / 2 + kk * kk / 4) ** (kk / 2)
            ratio = float(mom) / bnd
            worst = max(worst, ratio)
            delta = 5 * math.sqrt(kk * float(mu)) + 2 * kk
            tail = sum(c for w, c in cnt.items() if abs(w - mu) >= delta) / tot
            ts = sorted(set(abs(w - mu) for w in cnt))
            tstar = next(t for t in ts + [Fr(10 ** 9)] if sum(c for w, c in cnt.items() if abs(w - mu) >= t) / tot <= 2 ** -(kk + 1))
            print(p, kk, m, n, "| %.3f | %.4f | %.5f (%.5f) | %.3f  (delta=%.2f)" %
                  (float(mu), ratio, tail, (kk / 2) * 4 ** -kk, float(tstar), delta))
print("max moment ratio exact/bound:", round(worst, 4), "(must be <= 1)")
