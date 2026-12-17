# Checks for the card-3 lemma: u : {0,1}^w -> mu_m arbitrary.
#  (a) per block: L_{1,j}(u) <= (2/sin^2(pi/m)) * C(w,j) * (1-|E u|) for j>=1
#  (b) products on disjoint blocks: L_{1,k}(F) <= (4 w/sin^2(pi/m))^k
import itertools, math, random, sys
import numpy as np

def wht(vals, w):
    # vals: complex array of length 2^w indexed by x (bit i = coordinate i); returns hat f(S) indexed by S
    a = np.array(vals, dtype=complex)
    h = 1
    while h < len(a):
        for i in range(0, len(a), 2*h):
            x = a[i:i+h].copy(); y = a[i+h:i+2*h].copy()
            a[i:i+h] = x + y; a[i+h:i+2*h] = x - y
        h *= 2
    return a / len(a)

popc = [bin(i).count('1') for i in range(1 << 12)]

def levels(hat, w):
    L = [0.0]*(w+1)
    for S, c in enumerate(hat):
        L[popc[S]] += abs(c)
    return L

def rand_block(w, m, rng, mode):
    n = 1 << w
    if mode == 'uniform':
        h = [rng.randrange(m) for _ in range(n)]
    elif mode == 'sparse':      # nearly constant: few inputs differ
        base = rng.randrange(m); h = [base]*n
        for _ in range(rng.randint(1, 3)):
            h[rng.randrange(n)] = rng.randrange(m)
    elif mode == 'biased':
        base = rng.randrange(m); q = rng.random()*0.5
        h = [base if rng.random() > q else rng.randrange(m) for _ in range(n)]
    else:  # 'coset': values in a coset of a subgroup (constant under some characters)
        d = rng.choice([x for x in range(1, m+1) if m % x == 0])
        h = [(rng.randrange(m // d) * d + 1) % m for _ in range(n)]
    return h

def check(seed=1, trials=4000):
    rng = random.Random(seed)
    worst_a = 0.0; worst_b = 0.0
    for t in range(trials):
        m = rng.choice([2, 3, 6])
        A = 2/math.sin(math.pi/m)**2
        zeta = np.exp(2j*math.pi/m)
        # (a) single block
        w = rng.randint(1, 6)
        h = rand_block(w, m, rng, rng.choice(['uniform', 'sparse', 'biased', 'coset']))
        u = [zeta**v for v in h]
        hat = wht(u, w); L = levels(hat, w)
        gap = 1 - abs(sum(u)/len(u))
        for j in range(1, w+1):
            rhs = A*math.comb(w, j)*gap
            if L[j] > 1e-12:
                worst_a = max(worst_a, L[j]/rhs if rhs > 0 else float('inf'))
        # (b) product of l blocks on disjoint coordinates, total bits <= 12
        l = rng.randint(1, 5); ws = [rng.randint(1, 3) for _ in range(l)]
        if sum(ws) > 12: continue
        blocks = [rand_block(wi, m, rng, rng.choice(['uniform', 'sparse', 'biased', 'coset'])) for wi in ws]
        n = sum(ws); W = max(ws)
        offs = np.cumsum([0]+ws)
        F = []
        for x in range(1 << n):
            val = 1+0j
            for b, wi in enumerate(ws):
                xi = (x >> int(offs[b])) & ((1 << wi)-1)
                val *= zeta**blocks[b][xi]
            F.append(val)
        LF = levels(wht(F, n), n)
        for k in range(1, n+1):
            if LF[k] > 1e-12:
                worst_b = max(worst_b, LF[k]/(2*A*W)**k)
    return worst_a, worst_b

if __name__ == '__main__':
    a, b = check(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    print('max ratio (a) per-block bound:', a)
    print('max ratio (b) product bound  :', b)
