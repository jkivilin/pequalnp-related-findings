#!/usr/bin/env python3
"""Search for a SET of q = 2^n rows of width w = 2n - 3 in which every nonzero shift has
overlap >= 6, i.e. every nonzero vector is a difference of at least 3 unordered pairs.
Local search on the total deficit sum_a max(0, 3 - pairs(a)).  Prints the set when found; the
result is then re-verified from scratch."""
import random, sys, math, time
def verify(S, w):
    S = set(S)
    return min(sum(1 for r in S if (r ^ a) in S) for a in range(1, 1 << w))
def search(n, seed, budget):
    w = 2 * n - 3; q = 1 << n; N = 1 << w; rnd = random.Random(seed)
    S = rnd.sample(range(N), q); inS = [False] * N
    for x in S: inS[x] = True
    cnt = [0] * N
    for i in range(q):
        for j in range(i): cnt[S[i] ^ S[j]] += 1
    deficit = sum(max(0, 3 - c) for c in cnt[1:])
    T = 1.0; t0 = time.time(); steps = 0
    while deficit > 0 and time.time() - t0 < budget:
        steps += 1
        i = rnd.randrange(q); x = S[i]; y = rnd.randrange(N)
        if inS[y]: continue
        delta = 0
        for j in range(q):
            if j == i: continue
            a = x ^ S[j]; c = cnt[a]
            if c <= 3: delta += 1
            cnt[a] = c - 1
        for j in range(q):
            if j == i: continue
            a = y ^ S[j]; c = cnt[a]
            if c < 3: delta -= 1
            cnt[a] = c + 1
        if delta <= 0 or rnd.random() < math.exp(-delta / T):
            S[i] = y; inS[x] = False; inS[y] = True; deficit += delta
        else:
            for j in range(q):
                if j == i: continue
                cnt[y ^ S[j]] -= 1; cnt[x ^ S[j]] += 1
        if steps % 2000 == 0: T = max(0.05, T * 0.995)
    return (sorted(S) if deficit == 0 else None), deficit, steps
for n, budget in ((5, 120), (6, 300)):
    best = None
    for seed in range(3):
        S, deficit, steps = search(n, seed, budget / 3)
        if S:
            m = verify(S, 2 * n - 3)
            print(f"n = {n}, width {2 * n - 3}: FOUND a set of {len(S)} rows with minimum overlap {m} "
                  f"(seed {seed}, {steps} steps): {S}")
            assert m >= 6 and len(set(S)) == 1 << n
            best = S; break
        else:
            print(f"n = {n}: seed {seed}: not found within budget; remaining deficit {deficit} after {steps} steps")
    sys.stdout.flush()
