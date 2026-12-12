#!/usr/bin/env python3
"""Project 164: checks for post 20341559.

J1  Joint-output step, arithmetic: N = n^(2H+10); product program O(n^(H+4) log n) bits against
    N; time exponent sqrt(N) + n^H against N; survivors 2^(m+1) n^D ((1+3/n^2)/2)^(m-2) against
    8 n^D e^(3(m-2)/n^2); the survivor program 32 n^D (m + D log2 n) bits against n^H, H = D + 6;
    failure probabilities 3/n^2 + 2(m-2) n^-6 + 1/4 < 1.
J2  Retrieval, the linear algebra (exact over F_2, random toy instances): private blocks of
    full column rank, combined blocks of full row rank, G injective on the direct sum of the
    images of the left kernels  ==>  the m rows of width m + 1 are independent, and every
    labelling is realised by a payload.  Also: without injectivity of G the rows can be
    dependent.
J3  Retrieval, the counts: expected witnesses 2^(1-w); bad-index bound log2 J + 1.45 L 2^(1-w)
    against L/B; the G list length B h^2 + 1; rebuild exponents; unary cost; metadata bits.
J4  Bad primes: at most m^2 (c+5) log2 n prime divisors of pair differences against n^3.
J5  Lower bound: log2( C(m-2, b-1) (n^c - 1) ) - 1 against m + (c - 1/2) log2 n."""
import math, random
random.seed(164)
print("J1")
for (n, H, c) in ((100, 7, 2), (1000, 10, 3)):
    D = H - 6; m = n + 2 + (n % 2); Nexp = 2 * H + 10
    k = 32 * n ** 4 * math.log(64 * float(n) ** (Nexp * c))
    prog = math.log(k * 2 * n ** H) / math.log(n)
    surv = (m + 1) * math.log(2) + D * math.log(n) + (m - 2) * (math.log1p(3 / n ** 2) - math.log(2))
    bound = math.log(8) + D * math.log(n) + 3 * (m - 2) / n ** 2
    sp = math.log(33 * n ** D * (m + D * math.log2(n))) / math.log(n)
    fail = 3 / n ** 2 + 2 * (m - 2) * n ** -6.0 + 8 * math.exp(3 * (m - 2) / n ** 2) / 33 + (m ** 2) * 2 * n ** -6.0
    print(f"  n = {n}, H = {H}: product program n^{prog:.2f} <= N = n^{Nexp}; time exponent n^{Nexp / 2:.0f} + n^{H} < n^{Nexp}; "
          f"ln(expected survivors) = {surv:.3f} <= {bound:.3f}; survivor program n^{sp:.2f} <= n^{H}; total failure probability <= {fail:.3f} < 1")

def rank(rows):
    basis = []
    for r in rows:
        for b in basis: r = min(r, r ^ b)
        if r: basis.append(r)
    return len(basis), basis
def solve(rows, labels, width):
    """payload with <row, payload> = label for all rows, by elimination; None if inconsistent"""
    aug = [(r << 1) | l for r, l in zip(rows, labels)]; piv = []
    for a in aug:
        for p, col in piv:
            if (a >> col) & 1: a ^= p
        if a >> 1:
            col = a.bit_length() - 1; piv = [(p ^ a if (p >> col) & 1 else p, c2) for p, c2 in piv] + [(a, col)]
        elif a & 1: return None
    x = 0
    for p, col in piv:
        if p & 1: x |= 1 << (col - 1)
    return x
print("J2")
ok = dep = 0
for trial in range(400):
    B = 3; w = 2; h = 3 * w; a = [random.randint(2, 4) for _ in range(B)]; r = [random.randint(w, 2 * w - 1) for _ in range(B)]
    t = [a[i] + r[i] for i in range(B)]; R = sum(r); m = sum(t)
    while True:
        P = [[random.getrandbits(a[i]) for _ in range(t[i])] for i in range(B)]; Hm = [[random.getrandbits(h) for _ in range(t[i])] for i in range(B)]
        if all(rank(P[i])[0] == a[i] and rank([(P[i][j] << h) | Hm[i][j] for j in range(t[i])])[0] == t[i] for i in range(B)): break
    def images(i):                      # image of the left kernel of P_i under the transfer block
        out = []
        for y in range(1, 1 << t[i]):
            pv = hv = 0
            for j in range(t[i]):
                if (y >> j) & 1: pv ^= P[i][j]; hv ^= Hm[i][j]
            if pv == 0: out.append(hv)
        return out
    U = [images(i) for i in range(B)]
    assert all(len(U[i]) == 2 ** r[i] - 1 and 0 not in U[i] for i in range(B))        # injective, dimension r_i
    def make_rows(G):                   # G[i][bit] = image (R+1 bits) of basis vector `bit` of block i
        rows = []; off = 0
        for i in range(B):
            for j in range(t[i]):
                sh = 0
                for bit in range(h):
                    if (Hm[i][j] >> bit) & 1: sh ^= G[i][bit]
                rows.append(((P[i][j] << off) << (R + 1)) | sh)
            off += a[i]
        return rows
    def injective(G):
        img = [[0]] * B
        for i in range(B):
            vals = [0]
            for u in U[i]:
                v = 0
                for bit in range(h):
                    if (u >> bit) & 1: v ^= G[i][bit]
                vals.append(v)
            img[i] = vals
        seen = set()
        for combo in ((x, y, z) for x in img[0] for y in img[1] for z in img[2]):
            s = combo[0] ^ combo[1] ^ combo[2]
            if s in seen: return False
            seen.add(s)
        return True
    for attempt in range(50):
        G = [[random.getrandbits(R + 1) for _ in range(h)] for _ in range(B)]
        rows = make_rows(G); inj = injective(G)
        if inj:
            assert rank(rows)[0] == m
            labels = [random.randrange(2) for _ in range(m)]; x = solve(rows, labels, m + 1)
            assert x is not None and all(bin(rw & x).count("1") % 2 == l for rw, l in zip(rows, labels)); ok += 1; break
        else:
            dep += rank(rows)[0] < m
print(f"  400 random toy instances (3 bins): with G injective on the direct sum the m rows of width m + 1 are independent and a payload realises random labels: {ok} cases; "
      f"non-injective G gave dependent rows in {dep} cases")
print("J3")
for n in (10 ** 6, 10 ** 9):
    K, eta = 64, 0.1; m = n + 2; Bn = math.ceil(K * math.log2(n)); w = math.floor(eta * math.sqrt(n / Bn)); h = 3 * w; u = m // Bn
    q = n ** 3.2; t = u + 2 * w; logJ = t * math.log2(q) + math.log2(w + 1); L = n * n
    badidx = logJ + 1.45 * L * 2.0 ** (1 - w)
    unary = Bn * (1 + math.sqrt(3) / eta) * 1.2
    meta = 3 * math.log2(n) + 2 * math.log2(q) + unary + 2 * math.log2(n) + math.log2(Bn * h * h + 1)
    print(f"  n = {n:.0e}: B = {Bn}, w = {w}, h = {h}; expected witnesses 2^(1-w) = 2^{1 - w}; log2 J = {logJ:.3e}; bad indices per subset <= {badidx:.3e} < L/B = {L / Bn:.3e}: {badidx < L / Bn}; "
          f"G list length {Bn * h * h + 1}; rebuild exponents log2 J = {logJ:.2e} and B h^2 + R <= {Bn * h * h + 2 * Bn * w:.2e} against n = {n:.0e}; "
          f"metadata without the hash point about {meta:.0f} bits = {meta / math.log2(n):.0f} log2 n")
print("J4")
for n, c in ((100, 2), (10 ** 4, 3)):
    bad = n * n * (c + 5) * math.log2(n)
    print(f"  n = {n}, c = {c}: prime divisors of pair differences <= {bad:.2e} < n^3 = {n ** 3:.2e}: {bad < n ** 3}")
print("J5")
for n, c in ((100, 2), (1000, 3), (10 ** 4, 2)):
    m = n + 2; b = m // 2
    lg = (math.lgamma(m - 1) - 2 * math.lgamma(b)) / math.log(2) + math.log2(n ** c - 1) - 1
    print(f"  n = {n}, c = {c}: needed program bits >= {lg:.2f}; m + (c - 1/2) log2 n = {m + (c - 0.5) * math.log2(n):.2f}; difference {lg - (m + (c - 0.5) * math.log2(n)):.2f}")
