# Check: Q: E^N -> E^tau (E = GF(2^m)) built from p homogeneity classes e (terms c*x_j^(2^s)*x_l^(2^s'), e = 2^s+2^s'),
# with N > 2*p*tau, has x0 != 0 with Q(lambda*x0) = Q(0) for all lambda in E (Chevalley-Warning claim).
import random, itertools
def gf(m, poly):
    def mul(a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> m: a ^= poly
        return r
    def pw(a, e):
        r = 1
        while e:
            if e & 1: r = mul(r, a)
            a = mul(a, a); e >>= 1
        return r
    return mul, pw
random.seed(7)
cases = [(3, 0b1011, 5, 1, 2), (3, 0b1011, 3, 1, 1), (4, 0b10011, 5, 1, 2), (4, 0b10011, 3, 1, 1), (3, 0b1011, 7, 1, 3), (3,0b1011,5,2,1)]
allok = True
for (m, poly, N, tau, p) in cases:
    mul, pw = gf(m, poly)
    q = 1 << m
    pairs = [(s, s2) for s in range(m) for s2 in range(s, m)]
    for trial in range(5):
        # choose p distinct classes e mod (q-1), then random terms within those classes
        bycls = {}
        for (s, s2) in pairs:
            e = ((1 << s) + (1 << s2)) % (q - 1)
            bycls.setdefault(e, []).append((s, s2))
        cls = random.sample(sorted(bycls), p)
        terms = []  # (out, coef, j, s, l, s2)
        for e in cls:
            for (s, s2) in bycls[e]:
                for j in range(N):
                    for l in range(N):
                        for o in range(tau):
                            if random.random() < 0.5:
                                terms.append((o, random.randrange(1, q), j, s, l, s2))
        def Q(x):
            out = [0] * tau
            for (o, c, j, s, l, s2) in terms:
                out[o] ^= mul(c, mul(pw(x[j], 1 << s), pw(x[l], 1 << s2)))
            return tuple(out)
        found = None
        for x in itertools.product(range(q), repeat=N):
            if any(x) and Q(x) == tuple([0] * tau):
                ok = all(Q(tuple(mul(lam, xi) for xi in x)) == tuple([0] * tau) for lam in range(q))
                if ok:
                    found = x; break
        pred = N > 2 * p * tau
        print(f"m={m} N={N} tau={tau} p={p} classes={cls} CW-predicts={pred} E-line-zero-found={found is not None}")
        if pred and found is None: allok = False
print("claim holds on all predicted cases" if allok else "CLAIM FAILED")
