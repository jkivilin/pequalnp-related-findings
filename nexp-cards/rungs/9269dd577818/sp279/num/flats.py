#!/usr/bin/env python3
"""Project 279: independent brute-force checks, not using the isotropy reduction (python3 -I flats.py).
(1) Constant affine k-flats of the explicit maps Q(x, y) = y + G(x), searched fibre by fibre.
(2) The counting inequality N_k >= 2^(n - t k) N_(k-1) and the degenerate bound, on random quadratic maps,
    where N_j = #{(x, u_1..u_j) : Q constant on x + span(u)} (all tuples, dependent ones included)."""
import sys, random, itertools, importlib.util
spec = importlib.util.spec_from_file_location("iso", "/home/jussi/sources/pequalnp/side-project279_workdir/num/iso.py")
iso = importlib.util.module_from_spec(spec); spec.loader.exec_module(iso)

def has_flat(S, k):
    """Does the set S (of ints) contain an affine k-flat? Depth-first over base point and directions."""
    Sset = set(S)
    def rec(pts, dim, cand):
        if dim == k: return True
        base = pts[0]
        for idx, p in enumerate(cand):
            u = base ^ p
            new = [a ^ u for a in pts]
            if all(a in Sset for a in new):
                allp = pts + new; aps = set(allp)
                if rec(allp, dim+1, [c for c in cand[idx+1:] if c not in aps]): return True
        return False
    S = sorted(S)
    for i, x in enumerate(S):
        if rec([x], 0, S[i+1:]): return True
    return False

def check_Q(name, Gtab, N, m, k, embed):
    """Q(x, y) = y + G(x) on N + m bits; embed maps a value of G to an m-bit integer."""
    vals = sorted(set(Gtab)); enc = {v: embed(v) for v in vals}
    fibres = {}
    for x in range(1 << N):
        g = enc[Gtab[x]]
        for y in range(1 << m): fibres.setdefault(y ^ g, []).append((x << m) | y)
    found = any(has_flat(S, k) for S in fibres.values())
    sizes = sorted(set(len(S) for S in fibres.values()))
    print("%s: n=%d t=%d k=%d fibres=%d sizes=%s constant affine %d-flat: %s" %
          (name, N+m, m, k, len(fibres), sizes, k, "FOUND" if found else "none"), flush=True)

def subfield_embed(N, m):
    """Linear injection of the subfield F_(2^m) of F_(2^N) into m-bit integers."""
    mul, pw, exp, log = iso.gf_tables(N); q = 1 << m
    g = exp[((1 << N)-1)//(q-1)]; elems = [0]; y = 1
    for i in range(q-1): elems.append(y); y = mul(y, g)
    basis = []; span = {0}
    for e in elems:
        if e not in span:
            basis.append(e); span |= {s ^ e for s in span}
    coord = {0: 0}
    for mask in range(1, q):
        v = 0
        for i in range(m):
            if (mask >> i) & 1: v ^= basis[i]
        coord[v] = mask
    return lambda v: coord[v]

if __name__ == "__main__":
    random.seed(3)
    # k = 2: y + x^3
    for m in (3, 4, 5):
        G = iso.trace_gold(m, m, 1, 1); check_Q("y + x^3 over F_(2^%d)" % m, G, m, m, 2, lambda v: v)
    # k = 3, m odd: y + Tr(c x^3), c a non-cube (c = g) and a cube (c = 1)
    for m in (3,):
        N = 2*m; mul, pw, exp, log = iso.gf_tables(N); emb = subfield_embed(N, m)
        check_Q("y + Tr(g x^3), E=F_(2^%d), F=F_(2^%d), g primitive (non-cube)" % (N, m), iso.trace_gold(N, m, exp[1], 1), N, m, 3, emb)
        check_Q("y + Tr(x^3) (c = 1, a cube)", iso.trace_gold(N, m, 1, 1), N, m, 3, emb)
    # k = 3, m even: y + x^3 + theta z^3 over F_16, theta = g (non-cube) and theta = g^3 (cube)
    m = 4; mulF, pwF, expF, logF = iso.gf_tables(m); q = 16
    for th, nm in ((expF[1], "theta = g (non-cube)"), (expF[3], "theta = g^3 (cube)")):
        G = [pwF(x & 15, 3) ^ mulF(th, pwF(x >> 4, 3)) for x in range(256)]
        check_Q("y + x^3 + theta z^3 over F_16, " + nm, G, 8, 4, 3, lambda v: v)
    # k = 4, m = 3: y + Tr_{F_512/F_8}(x^3)
    N = 9; emb = subfield_embed(9, 3)
    check_Q("y + Tr(x^3), E=F_512, F=F_8", iso.trace_gold(9, 3, 1, 1), 9, 3, 4, emb)
    # (2) counting inequality on random quadratic maps
    def cubes_count(Q, n, j):
        if j == 0: return 1 << n
        tot = 0
        for us in itertools.product(range(1 << n), repeat=j):
            span = [0]
            for u in us: span = span + [s ^ u for s in span]
            for x in range(1 << n):
                q0 = Q[x]
                if all(Q[x ^ s] == q0 for s in span): tot += 1
        return tot
    for (n, t) in ((4, 1), (4, 2), (5, 2), (5, 3)):
        worst = None
        for trial in range(6):
            coef = [[random.getrandbits(t) for j in range(n)] for i in range(n)]
            Q = [0]*(1 << n)
            for x in range(1 << n):
                bits = [i for i in range(n) if (x >> i) & 1]; s = 0
                for a in range(len(bits)):
                    for b in range(a, len(bits)): s ^= coef[bits[a]][bits[b]]
                Q[x] = s
            Ns = [cubes_count(Q, n, j) for j in range(0, 3)]
            ok = all(Ns[j] * 2**(t*j) >= 2**n * Ns[j-1] for j in (1, 2))
            worst = (Ns, ok) if worst is None or not ok else worst
            if not ok: break
        print("counting inequality n=%d t=%d: N_0,N_1,N_2 (one sample) %s; N_j 2^(t j) >= 2^n N_(j-1) in all 6 samples: %s" % (n, t, worst[0], worst[1]), flush=True)
