#!/usr/bin/env python3
"""Project 173: checks for post 20342974.

S1  Sign errors: for random gap vectors with |Delta_j| <= delta and orientation score
    z >= (1 - 1/(2n)) delta, and estimates within delta/4, the number of sign bits that
    disagree with the orientation is at most (2/3) m/n, and not all estimates are zero.
    Also the complement case and the first-half majority.
S2  Inner code: 2^a words of length b at distance >= b/8 exist when 2^a V(b, ceil(b/8) - 1) <= 2^b
    (a = floor(b/4)), b = 8..64; unique decoding of a line fails only with >= b/16 errors.
S3  Tensor decoding, exactly, with the [7,4] Hamming code as inner code (a wrong line needs
    2 errors): t = 2 and t = 3; every error pattern with fewer than 2^t errors is decoded
    correctly (random patterns and patterns concentrated on one sub-block), and some
    pattern with 2^t errors is not.
S4  Parameters: t = ceil(log k / log a); the code corrects fewer than (b/32)^t errors; errors
    present < 2 b^t / n; so 32^t <= n/2 is needed: the least log2 n for c - B = 1, 2, 3.
    m/k = 2 (b/a)^t x (padding)."""
import itertools, math, random
random.seed(173)
print("S1")
worst = 0.0; cnt = 0
for trial in range(4000):
    n = random.choice((8, 16, 64)); m = random.choice((64, 256, 1024)); delta = 1.0
    P = [0] * (m // 2) + [random.randrange(2) for _ in range(m // 2)]
    flip = random.random() < 0.5
    # gaps aligned with P (or its complement) up to a total deficit of m delta/(2n)
    budget = m * delta / (2 * n); D = []
    for j in range(m):
        s = 1 if P[j] == 0 else -1
        loss = min(budget, random.choice((0, 0, 0, random.uniform(0, 2 * delta)))); budget -= loss
        D.append(s * (delta - loss))
    if flip: D = [-x for x in D]
    z = sum((1 if P[j] == 0 else -1) * D[j] for j in range(m)) / m
    assert abs(z) >= (1 - 1 / (2 * n)) * delta - 1e-12
    est = [x + random.uniform(-delta / 4, delta / 4) for x in D]
    assert any(e != 0 for e in est)
    bits = [1 if e < 0 else 0 for e in est]
    if sum(bits[:m // 2]) > m // 4: bits = [1 - x for x in bits]
    errs = sum(1 for j in range(m) if bits[j] != P[j])
    assert errs <= (2 / 3) * m / n + 1e-9; worst = max(worst, errs / (m / n)); cnt += 1
print(f"  {cnt} random cases: sign errors after the first-half majority at most (2/3) m/n (largest {worst:.3f} m/n); never all estimates zero")
print("S2")
ok = True
for b in range(8, 65):
    a = b // 4; d = math.ceil(b / 8); vol = sum(math.comb(b, i) for i in range(0, d))
    ok &= (2 ** a) * vol <= 2 ** b
print(f"  b = 8..64: 2^a V(b, ceil(b/8) - 1) <= 2^b with a = floor(b/4): {ok}; a line is decoded wrongly only with at least ceil(b/8)/2 >= b/16 errors")

# Hamming [7,4]
G = [[1,0,0,0,1,1,0],[0,1,0,0,1,0,1],[0,0,1,0,0,1,1],[0,0,0,1,1,1,1]]
CW = {}
for msg in itertools.product((0, 1), repeat=4):
    cw = tuple(sum(msg[i] * G[i][j] for i in range(4)) % 2 for j in range(7)); CW[cw] = msg
def enc(msg): return [sum(msg[i] * G[i][j] for i in range(4)) % 2 for j in range(7)]
def dec(word):
    best = min(CW, key=lambda c: sum(x != y for x, y in zip(c, word))); return list(CW[best])
def tensor_encode(payload, t):
    # payload: nested lists of shape 4^t; encode along the last axis first, then outward
    if t == 1: return enc(payload)
    inner = [tensor_encode(p, t - 1) for p in payload]                    # 4 arrays of shape 7^(t-1)
    flat = [flatten(x) for x in inner]; cols = list(zip(*flat))
    enc_cols = [enc(list(c)) for c in cols]                                # each position: 4 -> 7 along the first axis
    return [unflatten([enc_cols[p][i] for p in range(len(cols))], t - 1) for i in range(7)]
def flatten(x): return [x] if not isinstance(x, list) else [y for z in x for y in flatten(z)]
def unflatten(v, t):
    if t == 0: return v[0]
    step = 7 ** (t - 1) if t > 1 else 1
    return v if t == 1 else [unflatten(v[i * step:(i + 1) * step], t - 1) for i in range(7)]
def tensor_decode(word, t):
    if t == 1: return dec(word)
    flat = [flatten(x) for x in word]; cols = list(zip(*flat))             # first axis has length 7
    dcols = [dec(list(c)) for c in cols]
    return [tensor_decode(unflatten([dcols[p][i] for p in range(len(cols))], t - 1), t - 1) for i in range(4)]
def rand_payload(t): return [random.randrange(2) for _ in range(4)] if t == 1 else [rand_payload(t - 1) for _ in range(4)]
print("S3")
for t in (2, 3):
    N = 7 ** t; fails_below = 0; trials = 0
    for trial in range(600 if t == 2 else 200):
        pl = rand_payload(t); cw = flatten(tensor_encode(pl, t))
        e = random.randint(0, 2 ** t - 1)
        pos = random.sample(range(N), e) if trial % 2 == 0 else random.sample(range(7 ** (t - 1) * 2), e) if e <= 7 ** (t - 1) * 2 else random.sample(range(N), e)
        w = cw[:]
        for p in pos: w[p] ^= 1
        fails_below += tensor_decode(unflatten(w, t), t) != pl; trials += 1
    # a failing pattern with 2^t errors: 2 errors in each of 2 lines ... built greedily by search
    found = False
    for attempt in range(4000):
        pl = rand_payload(t); cw = flatten(tensor_encode(pl, t)); w = cw[:]
        base = random.sample(range(7), 2)
        pos = [sum(d * 7 ** i for i, d in enumerate(digs)) for digs in itertools.product(base, repeat=t)]
        for p in pos: w[p] ^= 1
        if tensor_decode(unflatten(w, t), t) != pl: found = True; break
    print(f"  t = {t} (length {N}): {trials} patterns with fewer than 2^t = {2 ** t} errors, decoding failures: {fails_below}; a pattern with exactly {2 ** t} errors that fails was found: {found}")
    assert fails_below == 0
print("S4")
for cb in (1, 2, 3):
    lg = 8
    while True:
        b = lg; a = b // 4
        if a >= 2:
            t = math.ceil(cb * lg / math.log2(a))
            if 5 * t <= lg - 1: break
        lg *= 2
    lo, hi = lg // 2, lg
    while lo < hi:
        mid = (lo + hi) // 2; a = mid // 4
        if a >= 2 and 5 * math.ceil(cb * mid / math.log2(a)) <= mid - 1: hi = mid
        else: lo = mid + 1
    a = lo // 4; t = math.ceil(cb * lo / math.log2(a))
    print(f"  k = n^{cb}: 32^t <= n/2 first holds at log2 n = {lo} (b = {lo}, a = {a}, t = {t}); there m/k is about 2 (b/a)^t a = 2^{1 + t * math.log2(lo / a) + math.log2(a):.0f} = n^{(1 + t * math.log2(lo / a) + math.log2(a)) / lo:.3f}")
