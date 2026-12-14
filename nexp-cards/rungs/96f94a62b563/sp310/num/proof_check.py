#!/usr/bin/env python3
"""310: numerical validation of the proof that feedback r_i(z) = z_i * z_c(i) leaves no linear graph coordinates.
Self-contained; run: python3 -I proof_check.py

S = {(x,y,z) in F_2^(3n) : z_j = (x_j + r_j(z)) y_j for all j}; r_j(z) = z_j z_c(j) for j in I, 0 otherwise;
c(j) != j; I nonempty. Claim: for all linear maps alpha, beta there are c != 0 and s, s' in S with
s' = s + (alpha c, beta c, c). The proof uses only c in {e_i, e_k, e_i + e_k} (i in I, k = c(i)) and z supported
in {i, k}. Checks:
 (1) the coordinate lemma, all 2^7 cases per coordinate, by brute force;
 (2) for random alpha, beta and random tables, n = 2..7: a pair is found among the proof's candidates, and it is
     verified directly (both points in S, difference of the required form);
 (3) n = 2: ALL 2^8 pairs (alpha, beta) and all tables."""
import itertools, random

def coord_ok(zj, cj, aj, bj, rho, rho2):
    """is there (x_j, y_j) with z_j = (x_j + rho) y_j and z_j + c_j = (x_j + a_j + rho2)(y_j + b_j)?"""
    return any(zj == ((x ^ rho) & y) and (zj ^ cj) == ((x ^ aj ^ rho2) & (y ^ bj)) for x in (0, 1) for y in (0, 1))
def lemma_pred(zj, cj, aj, bj, rho, rho2):
    d = rho ^ rho2
    if cj == 0 and zj == 0: return True
    if cj == 0 and zj == 1: return bj == 0 and aj == d
    return bj == 1 or (aj ^ d) == 1
assert all(coord_ok(*t) == lemma_pred(*t) for t in itertools.product((0, 1), repeat=6))
print("(1) coordinate lemma: all 64 cases agree")

def rvec(n, table, z):
    return [(z[j] & z[table[j]]) if table[j] is not None else 0 for j in range(n)]
def in_S(n, table, x, y, z):
    r = rvec(n, table, z)
    return all(z[j] == ((x[j] ^ r[j]) & y[j]) for j in range(n))
def apply(M, c, n):
    return [sum(M[j][t] & c[t] for t in range(n)) & 1 for j in range(n)]
def find_pair(n, table, alpha, beta):
    I = [j for j in range(n) if table[j] is not None]
    for i in I:
        k = table[i]
        for csup in ((i,), (k,), (i, k)):
            c = [1 if j in csup else 0 for j in range(n)]
            a, b = apply(alpha, c, n), apply(beta, c, n)
            for zsup in ((), (i,), (k,), (i, k)):
                z = [1 if j in zsup else 0 for j in range(n)]
                z2 = [z[j] ^ c[j] for j in range(n)]
                rho, rho2 = rvec(n, table, z), rvec(n, table, z2)
                x, y, good = [0] * n, [0] * n, True
                for j in range(n):
                    sol = [(xx, yy) for xx in (0, 1) for yy in (0, 1)
                           if z[j] == ((xx ^ rho[j]) & yy) and z2[j] == ((xx ^ a[j] ^ rho2[j]) & (yy ^ b[j]))]
                    if not sol: good = False; break
                    x[j], y[j] = sol[0]
                if good:
                    x2 = [x[j] ^ a[j] for j in range(n)]; y2 = [y[j] ^ b[j] for j in range(n)]
                    assert in_S(n, table, x, y, z) and in_S(n, table, x2, y2, z2) and any(c)
                    return (c, z)
    return None
def random_table(n, rng):
    while True:
        t = [rng.choice([None] + [k for k in range(n) if k != j]) for j in range(n)]
        if any(v is not None for v in t): return t
rng = random.Random(310); total = 0
for n in range(2, 8):
    for _ in range(3000):
        table = random_table(n, rng)
        alpha = [[rng.getrandbits(1) for _ in range(n)] for _ in range(n)]
        beta = [[rng.getrandbits(1) for _ in range(n)] for _ in range(n)]
        assert find_pair(n, table, alpha, beta) is not None, (n, table, alpha, beta)
        total += 1
print("(2) random alpha, beta, tables, n = 2..7: a pair found in all %d trials" % total)
n = 2; cnt = 0
for table in ([1, None], [None, 0], [1, 0]):
    for bits in range(256):
        alpha = [[bits >> 0 & 1, bits >> 1 & 1], [bits >> 2 & 1, bits >> 3 & 1]]
        beta = [[bits >> 4 & 1, bits >> 5 & 1], [bits >> 6 & 1, bits >> 7 & 1]]
        assert find_pair(n, table, alpha, beta) is not None, (table, alpha, beta)
        cnt += 1
print("(3) n = 2: all %d (table, alpha, beta) have a pair" % cnt)
