#!/usr/bin/env python3
# SP453 toy checks (tiny sizes): one LTF over AC0[parity] circuits, the composed F_2 polynomial of PROOF.md
# Sections 3.A-3.C, its error events, and the counting step of Section 3.D. Standard library only.
import itertools, random

random.seed(453)
FAIL = []
NV = 8  # number of inputs x


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg)


# ---------- GF(2^l) and small-bias strings ----------
def irreducible(l):
    for c in range(1 << l, 1 << (l + 1)):
        if c & 1 == 0:
            continue
        ok = True
        for d in range(4, 1 << (l // 2 + 1)):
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


def seeds_blocks(l, tau, R, sample=None):
    """Seeds (alpha, beta) in GF(2^l)^2 (all of them, or a uniform sample) -> tau blocks of length R of sigma."""
    mod = irreducible(l)
    check(mod is not None, "irreducible l=%d" % l)
    pairs = [(al, be) for al in range(1 << l) for be in range(1 << l)] if sample is None else \
        [(random.randrange(1 << l), random.randrange(1 << l)) for _ in range(sample)]
    out = []
    for al, be in pairs:
        s = sbstring(al, be, tau * R, mod, l)
        out.append([s[q * R:(q + 1) * R] for q in range(tau)])
    return out


def anf_degree(tt, n):
    a = list(tt)
    for i in range(n):
        for m in range(1 << n):
            if m >> i & 1:
                a[m] ^= a[m ^ (1 << i)]
    return max([bin(m).count("1") for m in range(1 << n) if a[m]], default=-1)


# ---------- AC0[parity] circuits (Section 3.A) ----------
# gate = (op, children, neg); child = ('x', i, sign) literal (sign 1 = negated) or ('g', j)
def rand_circuit(depth):
    gates = []
    ops = ["OR", "AND", "XOR"]
    if depth == 1:
        ch = [("x", i, random.randint(0, 1)) for i in random.sample(range(NV), random.randint(2, 4))]
        gates.append((random.choice(ops), ch, random.randint(0, 1)))
    else:
        nb = random.randint(2, 4)
        for _ in range(nb):
            ch = [("x", i, random.randint(0, 1)) for i in random.sample(range(NV), random.randint(2, 4))]
            gates.append((random.choice(ops), ch, random.randint(0, 1)))
        top_op = random.choice(["OR", "AND"])  # keep an AND/OR at the top so depth 2 counts twice
        gates.append((top_op, [("g", j) for j in range(nb)] + [("x", random.randrange(NV), 1)], random.randint(0, 1)))
    return gates


def andor_depth(gates):
    dep = []
    for op, ch, neg in gates:
        d = max([dep[c[1]] for c in ch if c[0] == "g"], default=0)
        dep.append(d + (1 if op in ("OR", "AND") else 0))
    return dep[-1]


def child_val(c, x, vals):
    if c[0] == "x":
        return ((x >> c[1]) & 1) ^ c[2]
    return vals[c[1]]


def true_eval(gates, x):
    vals = []
    for op, ch, neg in gates:
        cv = [child_val(c, x, vals) for c in ch]
        if op == "OR":
            v = int(any(cv))
        elif op == "AND":
            v = int(all(cv))
        else:
            v = sum(cv) & 1
        vals.append(v ^ neg)
    return vals


def poly_eval(gates, x, blocks, tv):
    """Value at the Boolean point x of the F_2 polynomial of Section 3.A; also the gate events at TRUE inputs tv."""
    vals, event = [], False
    for g, (op, ch, neg) in enumerate(gates):
        cv = [child_val(c, x, vals) for c in ch]           # polynomial values of the children
        ct = [child_val(c, x, tv) for c in ch]             # true values of the children
        if op == "XOR":
            v = sum(cv) & 1
        else:
            vec = cv if op == "OR" else [1 ^ b for b in cv]
            prod = 1
            for sq in blocks:
                prod &= 1 ^ (sum(sq[i] & vec[i] for i in range(len(vec))) & 1)
            v = (1 ^ prod) if op == "OR" else prod
            vt = ct if op == "OR" else [1 ^ b for b in ct]
            if any(vt) and all((sum(sq[i] & vt[i] for i in range(len(vt))) & 1) == 0 for sq in blocks):
                event = True
        vals.append(v ^ neg)
    return vals[-1], event


# ---------- the top LTF: Lemmas 4.A and 4.C of sp435 with exact symmetric parts ----------
def top_setup(w, theta, ell=1):
    f = len(w)
    a = [abs(x) for x in w]
    sg = [0 if x >= 0 else 1 for x in w]
    th1 = theta + sum(a[i] for i in range(f) if w[i] < 0)
    W = max(1, max(a).bit_length())
    m = -(-W // ell)
    t = 1
    while (1 << ((t - 1) * ell)) < f:
        t += 1
    R = (m + t) * ell + t
    return dict(a=a, sg=sg, th1=th1, m=m, t=t, R=R, ell=ell, f=f)


def ltf(w, theta, e):
    return int(sum(wi * ei for wi, ei in zip(w, e)) >= theta)


def Yvals(T, e):
    u = [e[i] ^ T["sg"][i] for i in range(T["f"])]
    ell, t = T["ell"], T["t"]
    Y = [0] * t
    for k in range(T["m"]):
        Sk = sum(((T["a"][i] >> (k * ell)) & ((1 << ell) - 1)) * u[i] for i in range(T["f"]))
        for j in range(t):
            Y[j] += ((Sk >> (j * ell)) & ((1 << ell) - 1)) << ((k + j) * ell)
    return Y


def gamma_eval(T, Y, blocks):
    """Gamma_s of sp435 Lemma 4.C at the Boolean point Y; returns (value, carry-event flag at this point)."""
    R, t = T["R"], T["t"]
    c = (1 << R) - T["th1"]
    bit = lambda z, r: (z >> r) & 1
    P = [bit(Y[0], r) for r in range(R + 1)]
    Q = [bit(c, r) for r in range(R + 1)]
    for j in range(1, t):
        Yj = [bit(Y[j], r) if r < R else 0 for r in range(R + 1)]
        P2 = [P[r] ^ Q[r] ^ Yj[r] for r in range(R + 1)]
        Q2 = [0] + [(P[r] & Q[r]) ^ (Q[r] & Yj[r]) ^ (Yj[r] & P[r]) for r in range(R)]
        P, Q = P2, Q2
    D, E = P, Q
    g = D[R] ^ E[R]
    event = False
    for i in range(R):
        v = [(1 ^ D[j] ^ E[j]) if i < j < R else 0 for j in range(R)]
        allzero = all((sum(sq[j] & v[j] for j in range(R)) & 1) == 0 for sq in blocks)
        if any(v) and allzero:
            event = True
        g ^= D[i] & E[i] & int(allzero)
    return g, event


# ---------- end-to-end toy instances ----------
def run_instance(name, depths, w, theta, tau, l, tau_top, l_top, sample=None):
    M = len(w)
    circ = [rand_circuit(d) for d in depths]
    Nstar = max(len(ch) for C in circ for (op, ch, neg) in C)
    bseeds = seeds_blocks(l, tau, Nstar, sample)
    T = top_setup(w, theta)
    tseeds = seeds_blocks(l_top, tau_top, T["R"], sample)
    xs = range(1 << NV)
    etrue = [tuple(true_eval(C, x)[-1] for C in circ) for x in xs]
    target = [ltf(w, theta, etrue[x]) for x in xs]
    # bottom: per seed, the polynomial values; containment; degrees
    nb = len(bseeds)
    eidx = [[0] * (1 << NV) for _ in range(nb)]
    bev = [[False] * (1 << NV) for _ in range(nb)]
    maxdeg = []
    for C in circ:
        maxdeg.append(0)
    bound_b = 2 ** -tau + (tau * Nstar - 1) / 2 ** l
    gate_ev_count = {}
    tvs = [[true_eval(C, x) for x in xs] for C in circ]
    for b, blocks in enumerate(bseeds):
        for ci, C in enumerate(circ):
            tt = []
            for x in xs:
                v, ev = poly_eval(C, x, blocks, tvs[ci][x])
                tt.append(v)
                if ev:
                    bev[b][x] = True
                eidx[b][x] |= v << ci
            if b % 16 == 0:
                dg = anf_degree(tt, NV)
                maxdeg[ci] = max(maxdeg[ci], dg)
                check(dg <= tau ** andor_depth(C), "%s bottom degree %d > tau^d" % (name, dg))
    # per-gate event probabilities (exact over bottom seeds), against Lemma 4.B(ii)
    worst_gate = 0.0
    for ci, C in enumerate(circ):
        for x in range(0, 1 << NV, 7):
            tv = true_eval(C, x)
            vals = []
            for g, (op, ch, neg) in enumerate(C):
                if op == "XOR":
                    continue
                ct = [child_val(c, x, tv) for c in ch]
                vt = ct if op == "OR" else [1 ^ z for z in ct]
                if not any(vt):
                    continue
                cnt = sum(all((sum(sq[i] & vt[i] for i in range(len(vt))) & 1) == 0 for sq in blocks) for blocks in bseeds)
                worst_gate = max(worst_gate, cnt / nb)
                if sample is None:
                    check(cnt / nb <= bound_b + 1e-12, "%s gate event bound" % name)
    for b in range(nb):
        for x in xs:
            ex = sum(etrue[x][i] << i for i in range(M))
            if not bev[b][x]:
                check(eidx[b][x] == ex, "%s bottom containment b=%d x=%d" % (name, b, x))
    # top: table over e in {0,1}^M for each top seed
    nt = len(tseeds)
    lam = [[0] * (1 << M) for _ in range(nt)]
    tev = [[False] * (1 << M) for _ in range(nt)]
    bound_t = 2 ** -tau_top + (tau_top * T["R"] - 1) / 2 ** l_top
    for ti, blocks in enumerate(tseeds):
        for e in range(1 << M):
            ev_ = [(e >> i) & 1 for i in range(M)]
            if T["th1"] <= 0:
                g, ev = 1, False
            elif T["th1"] > sum(T["a"]):
                g, ev = 0, False
            else:
                g, ev = gamma_eval(T, Yvals(T, ev_), blocks)
            lam[ti][e], tev[ti][e] = g, ev
            if not ev:
                check(g == ltf(w, theta, ev_), "%s top containment t=%d e=%d" % (name, ti, e))
    # end-to-end: per-x error over the joint seed (b, t), against the union of the measured event probabilities
    wrong = [[sum(lam[ti][e] != tg for ti in range(nt)) for tg in (0, 1)] for e in range(1 << M)]
    ones = [sum(lam[ti][e] for ti in range(nt)) for e in range(1 << M)]
    toprate = [sum(tev[ti][e] for ti in range(nt)) / nt for e in range(1 << M)]
    maxerr, est = 0.0, 0
    for x in xs:
        err = sum(wrong[eidx[b][x]][target[x]] for b in range(nb)) / (nb * nt)
        ex = sum(etrue[x][i] << i for i in range(M))
        ub = sum(bev[b][x] for b in range(nb)) / nb + toprate[ex]
        check(err <= ub + 1e-12, "%s per-x error above the union of events x=%d" % (name, x))
        maxerr = max(maxerr, err)
        est += sum(ones[eidx[b][x]] for b in range(nb))
    est /= (nb * nt * (1 << NV))
    true_p = sum(target) / (1 << NV)
    print("%s: M=%d depths=%s N*=%d tau=%d l=%d | top R'=%d t=%d tau'=%d l'=%d | seeds %d x %d%s" %
          (name, M, depths, Nstar, tau, l, T["R"], T["t"], tau_top, l_top, nb, nt,
           " (uniform samples; Monte Carlo)" if sample else " (all seeds)"))
    print("   per-event bounds: bottom %.4f, carry %.4f" % (bound_b, bound_t))
    if sample is None:
        gate_msg = "max gate-event prob %.4f <= %.4f (checked)" % (worst_gate, bound_b)
    else:
        gate_msg = ("max gate-event frequency %.4f (Monte Carlo estimate over %d sampled seeds, NOT checked; "
                    "bound %.4f; exact check below)" % (worst_gate, nb, bound_b))
    print("   bottom degrees (ANF, every 16th seed) %s <= tau^d %s; %s" %
          (maxdeg, [tau ** andor_depth(C) for C in circ], gate_msg))
    print("   max per-x error %.4f; seed-averaged acceptance %.4f vs true %.4f" % (maxerr, est, true_p))
    return circ, T, bseeds, tseeds, eidx, lam, target


# ---------- Lemma 4.4 of sp429 (amplifier) ----------
from math import comb


def AK(K, a):
    TK = sum(comb(K - 1 + j, j) * a ** j for j in range(K))
    return 1 - (1 - a) ** K * TK


for K in range(1, 13):
    for a in range(-40, 41):
        check(AK(K, a) % (1 << K) == (a & 1), "A_K K=%d a=%d" % (K, a))
print("sp429 Lemma 4.4 (A_K): K = 1..12, a = -40..40 checked")

inst = []
inst.append(run_instance("I1", [2, 2, 1, 2], [5, -3, 4, 2], 3, 2, 5, 2, 6))
inst.append(run_instance("I2", [2, 1, 2, 2], [-7, 6, 5, -2], 1, 2, 5, 2, 6))
inst.append(run_instance("I3", [1, 2, 2, 1], [3, 3, -5, 9], 6, 1, 5, 1, 6))
inst.append(run_instance("I4", [2, 2, 2, 2], [11, -6, 7, 5], 9, 6, 12, 6, 12, sample=400))



# exact Lemma 4.B(ii) probabilities at I4's sizes (tau = 6, l = 12, N* = 4): for fixed alpha the tau parities are
# linear forms <bin(p_q(alpha)), bin(beta)> in beta, so Pr_beta[all vanish] = 2^(-rank); average over all alpha.
def rank_f2(vecs):
    basis, r = [], 0
    for v in vecs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
            r += 1
    return r


l4, tau4, Ns4 = 12, 6, 4
mod4 = irreducible(l4)
pw = []
for al in range(1 << l4):
    row, pp = [], 1
    for _ in range(tau4 * Ns4):
        row.append(pp)
        pp = gfmul(pp, al, mod4, l4)
    pw.append(row)
worst4 = 0.0
for v in range(1, 1 << Ns4):
    tot = 0.0
    for al in range(1 << l4):
        vecs = []
        for q in range(tau4):
            acc = 0
            for j in range(Ns4):
                if v >> j & 1:
                    acc ^= pw[al][q * Ns4 + j]
            vecs.append(acc)
        tot += 2.0 ** -rank_f2(vecs)
    pr = tot / (1 << l4)
    worst4 = max(worst4, pr)
    check(pr <= 2 ** -tau4 + (tau4 * Ns4 - 1) / 2 ** l4 + 1e-12, "exact Lemma 4.B(ii) at l=12 v=%d" % v)
print("exact gate-event probability at I4 sizes (all 15 nonzero v, all 2^24 seeds): max %.5f <= %.5f" %
      (worst4, 2 ** -tau4 + (tau4 * Ns4 - 1) / 2 ** l4))

# composed degree (tau = 1 bottoms, so the bound is below n): deg_x Q <= deg_e Lam * max deg P_i
circ, T, bseeds, tseeds, eidx, lam, target = inst[2]
M = 4
viol, tested = 0, 0
for b in range(0, len(bseeds), 64):
    dP = max(anf_degree([(eidx[b][x] >> i) & 1 for x in range(1 << NV)], NV) for i in range(M))
    for ti in range(0, len(tseeds), 256):
        dL = anf_degree(lam[ti], M)
        dQ = anf_degree([lam[ti][eidx[b][x]] for x in range(1 << NV)], NV)
        tested += 1
        if dQ > dL * dP:
            viol += 1
check(viol == 0, "composed degree bound")
print("composed degree deg_x Q <= deg_e Lam * max deg P (I3, tau = 1): %d seed pairs, %d violations" % (tested, viol))


# ---------- counting step (Section 3.D): amplifier + (a, b) split + one matrix product ----------
def mobius_int(vals, n, mod):
    c = list(vals)
    for i in range(n):
        for m in range(1 << n):
            if m >> i & 1:
                c[m] = (c[m] - c[m ^ (1 << i)]) % mod
    return c


def anf(tt, n):
    a = list(tt)
    for i in range(n):
        for m in range(1 << n):
            if m >> i & 1:
                a[m] ^= a[m ^ (1 << i)]
    return a


circ, T, bseeds, tseeds, eidx, lam, target = inst[0]
kappa, half = 2, 3  # x = (v, a, b): v = bits 0..1, a = bits 2..4, b = bits 5..7
omegas = [(b, ti) for b in random.sample(range(len(bseeds)), 16) for ti in random.sample(range(len(tseeds)), 16)]
Lam_size = len(omegas) << kappa
K = Lam_size.bit_length()  # floor(log2 |Lambda|) + 1
mod = 1 << K
cols = []  # one column per (lambda, monomial in (a, b)): (coefficient, a-mask, b-mask)
count = [[0] * (1 << half) for _ in range(1 << half)]
for (b, ti) in omegas:
    Q = [lam[ti][eidx[b][x]] for x in range(1 << NV)]
    coeffQ = anf(Q, NV)
    Qhat = [sum(1 for mm in range(1 << NV) if coeffQ[mm] and (mm & x) == mm) for x in range(1 << NV)]
    Phi = mobius_int([AK(K, q) % mod for q in Qhat], NV, mod)
    for v in range(1 << kappa):
        sub = {}
        for mm in range(1 << NV):
            if Phi[mm] and (mm & 3) & ~v == 0:  # the v-part of the monomial must be inside v
                key = mm >> kappa
                sub[key] = (sub.get(key, 0) + Phi[mm]) % mod
        for key, cf in sub.items():
            if cf:
                cols.append((cf, key & 7, key >> 3))
        for a_ in range(1 << half):
            for b_ in range(1 << half):
                count[a_][b_] += Q[v | (a_ << 2) | (b_ << 5)]
r = len(cols)
ok = True
for a_ in range(1 << half):
    for b_ in range(1 << half):
        uv = sum(cf for (cf, am, bm) in cols if (am & a_) == am and (bm & b_) == bm)  # (U V)[a, b]
        if uv % mod != count[a_][b_]:
            ok = False
check(ok, "counting identity (U V)[a,b] mod 2^K = #{lambda : Q = 1}")
print("counting step (I1): |Lambda| = %d, K = %d, inner dimension r = %d, identity %s" %
      (Lam_size, K, r, "holds on all 64 (a, b)" if ok else "FAILS"))

print("RESULT:", "ALL CHECKS PASSED" if not FAIL else "%d FAILURES" % len(FAIL))
