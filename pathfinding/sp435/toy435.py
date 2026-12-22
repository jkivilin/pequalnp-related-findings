#!/usr/bin/env python3
# SP435 toy checks (tiny sizes): Lemmas 4.A-4.D of PROOF.md and a composed toy circuit.
# Self-contained; no imports beyond the standard library.
import itertools, random, sys

random.seed(435)
FAIL = []

def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg)

# ---------- Lemma 4.A: digit decomposition ----------
def decompose(w, theta, ell):
    """Return (lits, a, theta1, m, t) with sum w_i x_i >= theta <=> sum a_i u_i >= theta1."""
    f = len(w)
    lits = [(1 if wi >= 0 else -1) for wi in w]
    a = [abs(wi) for wi in w]
    theta1 = theta + sum(abs(wi) for wi in w if wi < 0)
    W = max(1, max(a).bit_length())
    m = -(-W // ell)
    t = 1
    while (1 << ((t - 1) * ell)) < f:  # least t with 2^((t-1) ell) >= f
        t += 1
    return lits, a, theta1, m, t

def ybits(u, a, m, t, ell):
    """Y_j as integers, via block sums S_k."""
    Y = [0] * t
    for k in range(m):
        Sk = sum(((ai >> (k * ell)) & ((1 << ell) - 1)) * ui for ai, ui in zip(a, u))
        check(Sk < (1 << (t * ell)), "S_k fits in t digits")
        for j in range(t):
            T = (Sk >> (j * ell)) & ((1 << ell) - 1)
            Y[j] += T << ((k + j) * ell)
    return Y

cnt = 0
for trial in range(3000):
    f = random.randint(1, 6)
    W = random.randint(1, 9)
    w = [random.randint(-(1 << W) + 1, (1 << W) - 1) for _ in range(f)]
    theta = random.randint(-(1 << (W + 2)), 1 << (W + 2))
    ell = random.randint(1, 3)
    lits, a, theta1, m, t = decompose(w, theta, ell)
    check((1 << ((t - 1) * ell)) >= f, "t definition")
    for x in itertools.product((0, 1), repeat=f):
        u = [xi if s > 0 else 1 - xi for xi, s in zip(x, lits)]
        Y = ybits(u, a, m, t, ell)
        check(sum(Y) == sum(ai * ui for ai, ui in zip(a, u)), "sum Y_j = Sigma")
        check((sum(wi * xi for wi, xi in zip(w, x)) >= theta) == (sum(Y) >= theta1), "LTF = [sum Y >= theta']")
        cnt += 1
print("4.A digit decomposition: %d (LTF, x) pairs checked" % cnt)

# ---------- GF(2^l) and small-bias strings (Lemma 4.B) ----------
def irreducible(l):
    for c in range(1 << l, 1 << (l + 1)):
        if c & 1 == 0:
            continue
        ok = True
        for d in range(2, 1 << (l // 2 + 1)):
            if d.bit_length() - 1 < 1 or d.bit_length() - 1 > l // 2:
                continue
            r = c
            while r.bit_length() >= d.bit_length():
                r ^= d << (r.bit_length() - d.bit_length())
            if r == 0:
                ok = False
                break
        if ok:
            return c
    return None

def gfmul(x, y, mod, l):
    r = 0
    while y:
        if y & 1:
            r ^= x
        y >>= 1
        x <<= 1
        if x >> l:
            x ^= mod
    return r

def sbstring(alpha, beta, N, mod, l):
    s, p = [], 1
    for _ in range(N):
        s.append(bin(p & beta).count("1") & 1)
        p = gfmul(p, alpha, mod, l)
    return s

for l in (3, 4):
    mod = irreducible(l)
    check(mod is not None, "irreducible found")
    for N in (2, 5, 9):
        strings = [sbstring(al, be, N, mod, l) for al in range(1 << l) for be in range(1 << l)]
        worst = 0.0
        for c in range(1, 1 << N):
            e = sum((-1) ** (sum(((c >> j) & 1) * s[j] for j in range(N)) & 1) for s in strings) / len(strings)
            check(-1e-12 <= e <= (N - 1) / 2 ** l + 1e-12, "bias in [0,(N-1)/2^l] l=%d N=%d c=%d" % (l, N, c))
            worst = max(worst, e)
        print("4.B small-bias l=%d N=%d: max E(-1)^<c,s> = %.4f <= %.4f" % (l, N, worst, (N - 1) / 2 ** l))

# OR lemma: Pr[all tau parities vanish] <= 2^-tau + b
l = 4; mod = irreducible(l)
for tau, R in ((1, 4), (2, 3), (3, 2)):
    N = tau * R
    b = (N - 1) / 2 ** l
    strings = [sbstring(al, be, N, mod, l) for al in range(1 << l) for be in range(1 << l)]
    worst = 0.0
    for v in range(1, 1 << R):
        bad = sum(all(sum(((v >> j) & 1) * s[q * R + j] for j in range(R)) % 2 == 0 for q in range(tau)) for s in strings)
        pr = bad / len(strings)
        check(pr <= 2 ** -tau + b + 1e-12, "OR lemma tau=%d R=%d v=%d" % (tau, R, v))
        worst = max(worst, pr)
    print("4.B OR lemma tau=%d R=%d: max Pr = %.4f <= %.4f" % (tau, R, worst, 2 ** -tau + b))

# ---------- Lemma 4.C: comparison polynomial, symbolic over F_2 ----------
# multilinear F_2 polynomials as sets of frozensets
def padd(p, q):
    return p ^ q

def pmul(p, q):
    r = set()
    for s in p:
        for u in q:
            r ^= {s | u}
    return r

ONE = {frozenset()}
ZERO = set()

def const(c):
    return set(ONE) if c else set()

def var(i):
    return {frozenset([i])}

def deg(p):
    return max((len(s) for s in p), default=-1)

def peval(p, assign):
    return sum(all(assign[i] for i in s) for s in p) & 1

def gamma_poly(t, R1, c, sigma, tau):
    """Gamma_sigma in the t*R1 bits of Y (var index j*R1 + r = bit r of Y_j); c constant; sigma = tau rows of R1 bits."""
    Wd = R1 + 1
    P = [var(0 * R1 + r) if r < R1 else set() for r in range(Wd)]
    Q = [const((c >> r) & 1) for r in range(Wd)]
    for j in range(1, t):
        Z = [var(j * R1 + r) if r < R1 else set() for r in range(Wd)]
        Pn = [padd(padd(P[r], Q[r]), Z[r]) for r in range(Wd)]
        Qn = [set()] + [padd(padd(pmul(P[r], Q[r]), pmul(Q[r], Z[r])), pmul(Z[r], P[r])) for r in range(Wd - 1)]
        P, Q = Pn, Qn
    D, E = P, Q
    out = padd(D[R1], E[R1])
    for i in range(R1):
        term = pmul(D[i], E[i])
        for s in range(tau):
            lin = set(ONE)
            for j in range(i + 1, R1):
                if sigma[s][j]:
                    lin = padd(lin, padd(padd(set(ONE), D[j]), E[j]))
            term = pmul(term, lin)
        out = padd(out, term)
    return out

def gamma_exact(t, R1, c):
    """Same with the exact suffix AND (degree may be large)."""
    Wd = R1 + 1
    P = [var(r) if r < R1 else set() for r in range(Wd)]
    Q = [const((c >> r) & 1) for r in range(Wd)]
    for j in range(1, t):
        Z = [var(j * R1 + r) if r < R1 else set() for r in range(Wd)]
        Pn = [padd(padd(P[r], Q[r]), Z[r]) for r in range(Wd)]
        Qn = [set()] + [padd(padd(pmul(P[r], Q[r]), pmul(Q[r], Z[r])), pmul(Z[r], P[r])) for r in range(Wd - 1)]
        P, Q = Pn, Qn
    D, E = P, Q
    out = padd(D[R1], E[R1])
    for i in range(R1):
        term = pmul(D[i], E[i])
        for j in range(i + 1, R1):
            term = pmul(term, padd(D[j], E[j]))
        out = padd(out, term)
    return out

for (t, R1, tau) in ((1, 4, 2), (2, 3, 2), (2, 4, 1), (3, 3, 1)):
    l = 4; mod = irreducible(l)
    N = tau * R1
    b = (N - 1) / 2 ** l
    seeds = [(al, be) for al in range(1 << l) for be in range(1 << l)]
    for c in range(0, 1 << R1):
        ex = gamma_exact(t, R1, c)
        polys = []
        for (al, be) in seeds:
            s = sbstring(al, be, N, mod, l)
            sig = [s[q * R1:(q + 1) * R1] for q in range(tau)]
            g = gamma_poly(t, R1, c, sig, tau)
            check(deg(g) <= (tau + 2) * 2 ** (t - 1), "deg Gamma <= (tau+2)2^(t-1)")
            polys.append(g)
        worst = 0.0
        for Y in itertools.product(range(1 << R1), repeat=t):
            if sum(Y) + c >= 1 << (R1 + 1):
                continue  # outside the promise
            assign = {j * R1 + r: (Y[j] >> r) & 1 for j in range(t) for r in range(R1)}
            G = 1 if sum(Y) + c >= 1 << R1 else 0
            check(peval(ex, assign) == G, "exact carry-lookahead formula t=%d R=%d c=%d Y=%s" % (t, R1, c, Y))
            err = sum(peval(g, assign) != G for g in polys) / len(polys)
            check(err <= R1 * (2 ** -tau + b) + 1e-12, "Gamma error bound")
            worst = max(worst, err)
    print("4.C comparison t=%d R'=%d tau=%d: exact formula ok, degrees ok, max error %.4f <= %.4f"
          % (t, R1, tau, worst, R1 * (2 ** -tau + b)))

# ---------- Toy composition: THR o THR o THR, n = 6, M = 2, F = 2 ----------
# Symmetric gates evaluated exactly (Lemma 4.2 is exact for p <= 36100 kw, sp429); carries probabilistic.
def gate_poly_eval(w, theta, inputs, ell, tau, sigma_full):
    """Evaluate the gate polynomial of Lemma 4.D at Boolean 'inputs' (pointwise evaluation of the polynomial)."""
    lits, a, theta1, m, t = decompose(w, theta, ell)
    if theta1 <= 0:
        return 1
    if theta1 > sum(a):
        return 0
    u = [xi if s > 0 else 1 - xi for xi, s in zip(inputs, lits)]
    Y = ybits(u, a, m, t, ell)
    R1 = (m + t) * ell + t
    c = (1 << R1) - theta1
    # carry-save chain (bitwise, exact on promise inputs)
    P, Q = Y[0], c
    for j in range(1, t):
        Z = Y[j]
        P, Q = P ^ Q ^ Z, ((P & Q) | (Q & Z) | (Z & P)) << 1
    D, E = P, Q
    bit = lambda v, r: (v >> r) & 1
    out = bit(D, R1) ^ bit(E, R1)
    for i in range(R1):
        term = bit(D, i) & bit(E, i)
        if term:
            for s in range(tau):
                lin = 1
                for j in range(i + 1, R1):
                    if sigma_full[s * 64 + j]:
                        lin ^= 1 ^ bit(D, j) ^ bit(E, j)
                term &= lin
        out ^= term
    return out

# 4.C error bound, pointwise, over the full seed space of GF(2^7)
def gamma_eval(Y, c, R1, tau, sig, stride):
    P, Q = Y[0], c
    for Z in Y[1:]:
        P, Q = P ^ Q ^ Z, ((P & Q) | (Q & Z) | (Z & P)) << 1
    bit = lambda v, r: (v >> r) & 1
    out = bit(P, R1) ^ bit(Q, R1)
    for i in range(R1):
        term = bit(P, i) & bit(Q, i)
        if term:
            for s_ in range(tau):
                lin = 1
                for j in range(i + 1, R1):
                    if sig[s_ * stride + j]:
                        lin ^= 1 ^ bit(P, j) ^ bit(Q, j)
                term &= lin
        out ^= term
    return out

l = 7; mod = irreducible(l)
for (t, R1, tau) in ((1, 3, 3), (2, 3, 3), (3, 2, 3)):
    N = tau * R1
    b = (N - 1) / 2 ** l
    sigs = [sbstring(al, be, N, mod, l) for al in range(1 << l) for be in range(1 << l)]
    worst = 0.0
    for c in random.sample(range(1 << R1), min(3, 1 << R1)):
        for Y in itertools.product(range(1 << R1), repeat=t):
            if sum(Y) + c >= 1 << (R1 + 1):
                continue
            G = 1 if sum(Y) + c >= 1 << R1 else 0
            err = sum(gamma_eval(list(Y), c, R1, tau, sg, R1) != G for sg in sigs) / len(sigs)
            check(err <= R1 * (2 ** -tau + b) + 1e-12, "Gamma error bound (full space)")
            worst = max(worst, err)
    print("4.C full seed space l=7 t=%d R'=%d tau=%d: max error %.4f <= bound %.4f" % (t, R1, tau, worst, R1 * (2 ** -tau + b)))

# toy composition, nontrivial gates, seeds sampled from GF(2^16)^2 (Monte Carlo)
def gate_eval(w, theta, inputs, ell, tau, sig, stride):
    lits, a, theta1, m, t = decompose(w, theta, ell)
    if theta1 <= 0:
        return 1, 0
    if theta1 > sum(a):
        return 0, 0
    u = [xi if s_ > 0 else 1 - xi for xi, s_ in zip(inputs, lits)]
    Y = ybits(u, a, m, t, ell)
    R1 = (m + t) * ell + t
    c = (1 << R1) - theta1
    return gamma_eval(Y, c, R1, tau, sig, stride), R1

def nonconst_ltf(f, wmax):
    while True:
        w = [random.randint(-wmax, wmax) for _ in range(f)]
        vals = sorted(set(sum(wi * ui for wi, ui in zip(w, u)) for u in itertools.product((0, 1), repeat=f)))
        if len(vals) >= 2:
            return w, random.choice(vals[1:])

n, M, F = 6, 3, 3
l = 16; mod = irreducible(l)
tau, stride = 8, 64
b = (tau * stride - 1) / 2 ** l
NS = 600
sigs = [sbstring(random.randrange(1 << l), random.randrange(1 << l), tau * stride, mod, l) for _ in range(NS)]
for inst in range(3):
    bottom = [nonconst_ltf(n, 20) for _ in range(M * F)]
    mids = [nonconst_ltf(F, 3000) for _ in range(M)]
    top = nonconst_ltf(M, 50000)
    wiring = [[F * g + q for q in range(F)] for g in range(M)]
    tot_true, tot_est, worst, Rs = 0, 0.0, 0.0, set()
    for x in itertools.product((0, 1), repeat=n):
        y = [int(sum(wi * xi for wi, xi in zip(w, x)) >= th) for (w, th) in bottom]
        um = [int(sum(wi * y[k] for wi, k in zip(w, wiring[g])) >= th) for g, (w, th) in enumerate(mids)]
        C = int(sum(wi * ui for wi, ui in zip(top[0], um)) >= top[1])
        tot_true += C
        errs = 0
        for sg in sigs:
            mv = []
            for g, (w, th) in enumerate(mids):
                v, R1 = gate_eval(w, th, [y[k] for k in wiring[g]], 1, tau, sg, stride)
                mv.append(v); Rs.add(("m", g, R1))
            Cp, R1 = gate_eval(top[0], top[1], mv, 1, tau, sg, stride)
            Rs.add(("t", 0, R1))
            errs += (Cp != C)
            tot_est += Cp
        worst = max(worst, errs / NS)
    bound = sum(r for (_, _, r) in Rs) * (2 ** -tau + b)
    print("toy THR o THR o THR (n=6, M=F=3) inst %d: Pr[C=1] = %.4f, mean over seeds Pr[Q=1] = %.4f, "
          "max per-x seed error %.4f (union bound %.4f, Monte Carlo %d seeds)" % (inst, tot_true / 2 ** n, tot_est / NS / 2 ** n, worst, bound, NS))
    check(worst <= bound + 0.05, "toy composition error within bound (+0.05 sampling slack)")

print("FAILURES:", len(FAIL))
sys.exit(1 if FAIL else 0)
