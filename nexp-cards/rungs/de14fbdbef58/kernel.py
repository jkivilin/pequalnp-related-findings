#!/usr/bin/env python3
"""Card de14fbdbef58 (self-contained; python3 -I kernel.py).
H^T sends a polynomial P over GF(q), deg P < d, to the bits Tr(v P(u)), (u, v) in GF(q)^2.  For a 0/1 vector c on
the positions (u, v) put  w_u(c) = sum of the v with c[(u, v)] = 1  (a field element).
Claims checked here for q = 4, 8, 16 and several d (the card has d = floor(q/256); the facts do not depend on that):
 (K) H c = 0  iff  sum_u w_u(c) u^j = 0 for all j < d       [exhaustive for q = 4; 20000 random c otherwise,
     plus all c of weight <= 2 and a sample of weight 3]
 (R) rank H = b d                                             [Gaussian elimination]
 (Z) every nonzero polynomial P has at most (1/2 + (d-1)/(2q)) q^2 zero bits in its row   [all P for small cases,
     random P otherwise]
 (D) minimum number of distinct u in the support of a nonzero c in ker H with w(c) != 0 is d + 1
     [via the weight distribution of the kernel of the q-ary check matrix (u^j); exhaustive for q = 4, 8 small d]"""
import itertools, random
IRR = {2: 0b111, 3: 0b1011, 4: 0b10011}
def mk(b):
    q = 1 << b
    def mul(x, y):
        z = 0
        while y:
            if y & 1: z ^= x
            y >>= 1; x <<= 1
            if x & q: x ^= IRR[b]
        return z
    def pw(x, e):
        z = 1
        for _ in range(e): z = mul(z, x)
        return z
    def tr(x):
        t = 0; y = x
        for _ in range(b): t ^= y; y = mul(y, y)
        return t & 1
    return q, mul, pw, tr
rng = random.Random(7)
for b, ds in ((2, (1, 2, 3)), (3, (1, 2, 4)), (4, (1, 3, 5))):
    q, mul, pw, tr = mk(b)
    pos = [(u, v) for u in range(q) for v in range(q)]; N = q * q
    for d in ds:
        # rows of H: basis polynomials e * X^j, e a bit of the coefficient
        rows = []
        for j in range(d):
            for e in range(b):
                coef = 1 << e
                rows.append([tr(mul(v, mul(coef, pw(u, j)))) for (u, v) in pos])
        def Hc(c): return [sum(x & y for x, y in zip(row, c)) & 1 for row in rows]
        def cond(c):
            w = [0] * q
            for (u, v), bit in zip(pos, c):
                if bit: w[u] ^= v
            for j in range(d):
                s = 0
                for u in range(q): s ^= mul(w[u], pw(u, j))
                if s: return False
            return True
        if N <= 16: tests = itertools.product((0, 1), repeat=N)
        else:
            tests = [tuple(rng.randint(0, 1) for _ in range(N)) for _ in range(20000)]
            for i in range(N):
                for j in range(i, N):
                    c = [0] * N; c[i] = 1; c[j] = 1; tests.append(tuple(c))
            for _ in range(20000):
                c = [0] * N
                for i in rng.sample(range(N), 3): c[i] = 1
                tests.append(tuple(c))
        badK = sum((not any(Hc(c))) != cond(c) for c in tests)
        # rank
        M = [int("".join(map(str, row)), 2) for row in rows]; rank = 0
        for bit in reversed(range(N)):
            piv = next((i for i in range(rank, len(M)) if M[i] >> bit & 1), None)
            if piv is None: continue
            M[rank], M[piv] = M[piv], M[rank]
            for i in range(len(M)):
                if i != rank and M[i] >> bit & 1: M[i] ^= M[rank]
            rank += 1
        # zero fraction
        polys = itertools.product(range(q), repeat=d) if q ** d <= 5000 else [tuple(rng.randrange(q) for _ in range(d)) for _ in range(3000)]
        worst = 0
        for P in polys:
            if not any(P): continue
            z = 0
            for (u, v) in pos:
                val = 0
                for j, cf in enumerate(P): val ^= mul(cf, pw(u, j))
                z += 1 - tr(mul(v, val))
            worst = max(worst, z)
        boundZ = N // 2 + (d - 1) * q // 2
        # (D): minimum support of a nonzero w in GF(q)^q with sum_u w_u u^j = 0 for j < d
        minsup = None
        if q ** min(d + 1, q) <= 300000:
            for size in range(1, q + 1):
                found = False
                for U in itertools.combinations(range(q), size):
                    for vals in itertools.product(range(1, q), repeat=size):
                        ok = True
                        for j in range(d):
                            s = 0
                            for u, val in zip(U, vals): s ^= mul(val, pw(u, j))
                            if s: ok = False; break
                        if ok: found = True; break
                    if found: break
                if found: minsup = size; break
        print(f"q={q} d={d}: (K) mismatches {badK}; (R) rank {rank} = b*d {b * d}; (Z) worst zeros {worst} <= bound {boundZ}: {worst <= boundZ}; (D) min support {minsup} (d+1 = {d + 1})")
