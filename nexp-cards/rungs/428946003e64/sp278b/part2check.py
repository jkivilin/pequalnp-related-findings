"""Sanity checks for part (2) lemmas R6 (rank lemma) and R7 (polynomial lemma) on small cases.

R6: for G a set of sites (u,v) in F_q^2 and W = {P : deg P < d, Tr(v P(u)) = 0 on G},
    |G|/N < 2^-dim W + (d-1)/q.
R7: S in F2^r with codim-1 subspaces V_s and s'-s outside V_s for s != s' has |S| <= 1 + r.
"""
import itertools, random

def gf_mul(a, b, mod, b_bits):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> b_bits: a ^= mod
    return r

def tr(x, mod, b_bits):
    t, y = 0, x
    for _ in range(b_bits):
        t ^= y
        y = gf_mul(y, y, mod, b_bits)
    return t & 1  # trace lies in F2 = {0,1}

def rank_lemma(q_bits, mod, d, trials, rng):
    q = 1 << q_bits; N = q * q
    # basis of polynomials over F_q of degree < d, as F2 space: P = beta * X^j, beta in a basis of F_q
    basis = [(1 << t, j) for j in range(d) for t in range(q_bits)]
    def ev(Pcoeffs, u):  # Pcoeffs list of d field elements
        acc, pw = 0, 1
        for c in Pcoeffs:
            acc ^= gf_mul(c, pw, mod, q_bits); pw = gf_mul(pw, u, mod, q_bits)
        return acc
    # column vector of site (u,v): bits Tr(v * beta * u^j) for basis elements
    cols = {}
    for u in range(q):
        for v in range(q):
            bits = 0
            for k, (beta, j) in enumerate(basis):
                coeffs = [0] * d; coeffs[j] = beta
                if tr(gf_mul(v, ev(coeffs, u), mod, q_bits), mod, q_bits): bits |= 1 << k
            cols[(u, v)] = bits
    r = len(basis)
    def rank(vecs):
        piv = []
        for x in vecs:
            for p in piv: x = min(x, x ^ p)
            if x: piv.append(x)
        return len(piv)
    worst = 0.0
    sites = list(cols)
    for t in range(trials):
        mode = t % 3
        if mode == 0:  # random density
            dens = rng.choice([0.01, 0.03, 0.06, 0.125, 0.25, 0.5, 0.6])
            G = [s for s in sites if rng.random() < dens]
        else:  # common zero set of a random subspace of k polynomials (extremal shape)
            k = rng.randint(1, min(4, r))
            Ps = [rng.getrandbits(r) or 1 for _ in range(k)]
            G = [s for s in sites if all(bin(cols[s] & P).count('1') % 2 == 0 for P in Ps)]
        dimW = r - rank([cols[s] for s in G])
        lhs = len(G) / N; rhs = 2.0 ** -dimW + (d - 1) / q
        assert lhs < rhs or len(G) == 0, (q_bits, d, len(G), dimW)
        worst = max(worst, lhs / rhs)
    return worst

def poly_lemma(r):
    pts = list(range(1 << r)); best = 0
    def ok(S):
        for s in S:
            if not any(all(bin(lam & (s ^ t)).count('1') % 2 == 1 for t in S if t != s)
                       for lam in range(1, 1 << r)):
                return False
        return True
    for size in range(1, (1 << r) + 1):
        if any(ok(S) for S in itertools.combinations(pts, size)): best = size
        else: break
    return best

if __name__ == '__main__':
    rng = random.Random(278)
    for q_bits, mod, d in [(3, 0b1011, 2), (3, 0b1011, 3), (4, 0b10011, 2), (4, 0b10011, 3)]:
        print('R6 q=2^%d d=%d: max |G|/N / bound = %.4f (must be < 1)' % (q_bits, d, rank_lemma(q_bits, mod, d, 300, rng)))
    for r in (2, 3, 4):
        print('R7 k=1 r=%d: largest separated system %d (bound 1+r = %d)' % (r, poly_lemma(r), 1 + r))
