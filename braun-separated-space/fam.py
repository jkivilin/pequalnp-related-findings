#!/usr/bin/env python3
"""Polynomial systems (multilinear, over F2) for the separated-space computation, and a driver for pcclose.
A polynomial is a frozenset of monomials; a monomial is a bitmask of variables. Boolean axioms are implicit."""
import itertools, subprocess, sys, random
def mul(p, q):
    r = set()
    for a in p:
        for b in q: r ^= {a | b}
    return frozenset(r)
ONE = frozenset({0})
def var(i): return frozenset({1 << i})
def add(*ps):
    r = set()
    for p in ps: r ^= set(p)
    return frozenset(r)
def clause(forms):
    """clause polynomial prod (1 - g_i) for true-indicators g_i (polynomials, here affine forms); zero exactly on satisfying points"""
    p = ONE
    for g in forms: p = mul(p, add(ONE, g))
    return p
def lit(i, positive): return var(i) if positive else add(ONE, var(i))
def bitphp(m, l, compact):
    b = lambda i, t: i * l + t; F = []
    for i, j in itertools.combinations(range(m), 2):
        if compact: F.append(clause([add(var(b(i, t)), var(b(j, t))) for t in range(l)]))       # E_ij = prod (1 - b_it - b_jt)
        else:
            for z in itertools.product((0, 1), repeat=l):
                F.append(clause([lit(b(i, t), z[t] == 0) for t in range(l)] + [lit(b(j, t), z[t] == 0) for t in range(l)]))
    return m * l, F
def php(m, n, functional=False, onto=False):
    x = lambda i, j: i * n + j; F = [clause([var(x(i, j)) for j in range(n)]) for i in range(m)]
    for j in range(n):
        for i, k in itertools.combinations(range(m), 2): F.append(clause([lit(x(i, j), False), lit(x(k, j), False)]))
    if functional:
        for i in range(m):
            for j, k in itertools.combinations(range(n), 2): F.append(clause([lit(x(i, j), False), lit(x(i, k), False)]))
    if onto: F += [clause([var(x(i, j)) for i in range(m)]) for j in range(n)]
    return m * n, F
def tseitin(edges, nv, charge, linear):
    inc = {u: [e for e, (a, b) in enumerate(edges) if u in (a, b)] for u in range(nv)}; F = []
    for u in range(nv):
        if linear: F.append(add(*([var(e) for e in inc[u]] + ([ONE] if charge[u] else []))))    # the parity equation itself
        else:
            for bits in itertools.product((0, 1), repeat=len(inc[u])):
                if sum(bits) % 2 != charge[u]: F.append(clause([lit(e, bt == 0) for e, bt in zip(inc[u], bits)]))
    return len(edges), F
def grid(a, b):
    idx = lambda i, j: (i % a) * b + (j % b); E = set()
    for i in range(a):
        for j in range(b): E.add(tuple(sorted((idx(i, j), idx(i + 1, j))))); E.add(tuple(sorted((idx(i, j), idx(i, j + 1)))))
    return sorted(e for e in E if e[0] != e[1]), a * b
def ordering(n, total=True):
    """linear ordering principle: no minimal element. x(i,j) for i<j means i before j."""
    P = {}; c = 0
    for i, j in itertools.combinations(range(n), 2): P[(i, j)] = c; c += 1
    def before(i, j): return (P[(i, j)], True) if i < j else (P[(j, i)], False)      # literal "i before j"
    F = []
    for i, j, k in itertools.permutations(range(n), 3):
        if i < j and i < k:      # transitivity as cyclic exclusion: not (i<j and j<k and k<i)
            a, b_, c_ = before(i, j), before(j, k), before(k, i)
            F.append(clause([lit(a[0], not a[1]), lit(b_[0], not b_[1]), lit(c_[0], not c_[1])]))
    for j in range(n): F.append(clause([lit(*before(i, j)) for i in range(n) if i != j]))   # some i is before j
    return c, F
def random_kcnf(n, m, k, seed):
    rnd = random.Random(seed); F = []
    for _ in range(m):
        vs = rnd.sample(range(n), k); F.append(clause([lit(x, rnd.random() < 0.5) for x in vs]))
    return n, F
def random_kxor(n, m, k, seed, linear):
    rnd = random.Random(seed); F = []
    for _ in range(m):
        vs = rnd.sample(range(n), k); b = rnd.randrange(2)
        if linear: F.append(add(*([var(x) for x in vs] + ([ONE] if b else []))))
        else:
            for bits in itertools.product((0, 1), repeat=k):
                if sum(bits) % 2 != b: F.append(clause([lit(x, bt == 0) for x, bt in zip(vs, bits)]))
    return n, F
def run(v, F, B):
    G = [p for p in F if p and max(bin(m).count('1') for m in p) <= B]
    inp = f'{v} {B} {len(G)}\n' + '\n'.join(f'{len(p)} ' + ' '.join(map(str, p)) for p in G) + '\n'
    out = subprocess.run(['./pcclose'], input=inp, capture_output=True, text=True).stdout.split('\n')
    res = {}
    for line in out:
        t = line.split()
        if t and t[0] == 'k': res[int(t[1])] = (int(t[3]), int(t[5]), int(t[7]))
    return res
def profile(name, v, F, Bmax, kmax=3):
    print(f'{name}: v = {v}, {len(F)} axioms, widths up to {max(max(bin(m).count("1") for m in p) for p in F)}')
    for B in range(1, Bmax + 1):
        r = run(v, F, B)
        refuted = r[0][2] == 0
        print(f'   B = {B}: ' + ('1 is derivable; nothing is separated' if refuted else 'max separated dimension for k = ' + ', '.join(f'{k}: {r[k][2]}/{r[k][0]}' for k in range(1, min(kmax, B) + 1))), flush=True)
        if refuted: break
if __name__ == '__main__':
    v, F = bitphp(5, 2, True); profile('bit-PHP 5 into 4, compact base Q', v, F, 6)
    v, F = bitphp(5, 2, False); profile('bit-PHP 5 into 4, CNF clause polynomials', v, F, 6)
    E, nv = grid(3, 3); v, F = tseitin(E, nv, [1] + [0] * (nv - 1), False); profile('Tseitin, 3x3 torus, odd charge, CNF', v, F, 6)
    v, F = tseitin(E, nv, [1] + [0] * (nv - 1), True); profile('Tseitin, 3x3 torus, odd charge, parity equations', v, F, 3)
    v, F = php(4, 3); profile('unary PHP 4 into 3', v, F, 6)
def tseitin_mod3(n, steps, charge):
    """Boolean edge variables on the circulant graph C_n(steps), each edge oriented u -> u+s; vertex u requires
    (sum of out-edges) - (sum of in-edges) = charge[u] mod 3. Unsatisfiable when the charges do not sum to 0 mod 3."""
    edges = [(u, (u + s) % n) for s in steps for u in range(n)]; F = []
    for u in range(n):
        inc = [(e, 1 if a == u else -1) for e, (a, b) in enumerate(edges) if u in (a, b)]
        for bits in itertools.product((0, 1), repeat=len(inc)):
            if sum(sg * bt for (e, sg), bt in zip(inc, bits)) % 3 != charge[u] % 3:
                F.append(clause([lit(e, bt == 0) for (e, sg), bt in zip(inc, bits)]))
    return len(edges), F
