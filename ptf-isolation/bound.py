"""Size of a fan-in-2 circuit for a strict degree-t threshold table (t = ceil(log2 k)) against the cap floor(2^k/(64k)).
m = number of monomials of degree <= t in k variables.  Integer weights of absolute value <= m^(m/2) exist (Cramer +
Hadamard), so W = ceil((m/2) log2 m) + 1 bits each.  Circuit: m - k - 1 ANDs for the monomials, m*W ANDs to select
the weights, m ripple additions of (W + L)-bit numbers at 5 gates per bit (L = ceil(log2 m)), a comparison of
2 (W + L) gates.  Exact integers."""
import math
def G(k):
    t = (k - 1).bit_length(); m = sum(math.comb(k, d) for d in range(t + 1))
    L = (m - 1).bit_length(); W = -((-m * math.ceil(math.log2(m) * 2**20)) // (2 * 2**20)) + 1
    return t, m, (m - k - 1) + m * W + 5 * m * (W + L) + 2 * (W + L)
last_bad = None
for k in range(4, 3001):
    t, m, g = G(k); cap = 2**k // (64 * k)
    if g > cap: last_bad = k
    if k in (8, 16, 24, 32, 64, 128, 200, 256, 257, 300, 400, 512, 513, 1024, 1025):
        print(f'k={k} t={t} log2 m={math.log2(m):.1f} log2 size={math.log2(g):.1f} log2 cap={math.log2(cap) if cap else float("-inf"):.1f} {"UNDER" if g <= cap else "over"}')
print('largest k in 4..3000 where this circuit is over the cap:', last_bad)
