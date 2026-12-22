# Toy end-to-end check of the T1w assembly (PROOF.md Section 4), WITHOUT the amplifier and the
# matrix product (those are sp429 Lemmas 4.4/4.5 + Coppersmith, unchanged): live set by E1
# (conditional expectations), residualisation E2, one polynomial per offset (Lemma S), atoms
# X_g(v,a,b) and C_g(a,b) bucketed by sp429 Lemma 4.5, F(w) computed exactly per column.
# Checks: (1) #touched <= kappa W / n; (2) C_g(w) = [X_g(.,w) == 1], Z_g = 0 on constant columns,
# N_j(x) = F_j(w) + |z_j(x)|, |z_j| <= |T_j|; (3) |ideal - target| <= Pr[some P_j wrong] and
# |estimate - ideal| <= Pr[(v,w) dirty].
import os, sys, random, itertools, math
from fractions import Fraction as Fr
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lemS import Lemma, hvals

def nextprime(m):
    m = max(m, 2)
    while any(m % d == 0 for d in range(2, int(m ** 0.5) + 1)):
        m += 1
    return m

def rand_circuit(n, m, rng):
    gates = []
    for _ in range(m):
        sz = rng.choice([1, 1, 2, 2, 3, n // 2, n])
        S = sorted(rng.sample(range(n), sz))
        wts = {i: rng.choice([-3, -2, -1, 1, 2, 3]) for i in S}
        th = rng.randint(-3, 4)
        gates.append((S, wts, th))
    top = [rng.randint(0, 1) for _ in range(m + 1)]
    return gates, top

def wires(C):
    return sum(len(S) for S, _, _ in C[0]) + len(C[0])

def choose_live(circs, n, kappa):
    # E1: conditional expectations with the exact conditional probability
    gates = [g for C in circs for g in C[0]]
    chosen = []
    def expect(chosen):
        U = [i for i in range(n) if i not in chosen]; r = kappa - len(chosen)
        e = Fr(0)
        for S, _, _ in gates:
            if any(i in chosen for i in S): e += 1
            else:
                out = len([i for i in U if i not in S])
                e += 1 - Fr(comb(out, r), comb(len(U), r))
        return e
    E0 = expect(chosen)
    for _ in range(kappa):
        best = min((i for i in range(n) if i not in chosen), key=lambda i: expect(chosen + [i]))
        chosen.append(best)
    return sorted(chosen), E0

def ltf(S, wts, th, x):
    return int(sum(wts[i] * x[i] for i in S) >= th)

def bucket(alphas, betas, B):
    # sp429 Lemma 4.5: sort (alpha,1),(beta,0) lexicographically, cut into B blocks of <= ceil(2N/B)
    N = len(alphas)
    items = sorted([(al, 1, a) for a, al in enumerate(alphas)] + [(be, 0, b) for b, be in enumerate(betas)],
                   key=lambda t: (t[0], t[1]))
    size = -(-2 * N // B)
    pi = [0] * N; sg = [0] * N
    for pos, (val, tag, idx) in enumerate(items):
        if tag == 1: pi[idx] = pos // size
        else: sg[idx] = pos // size
    return pi, sg

def run(n, kappa, circs, h, kk, lemargs, B, rng):
    k = len(circs)
    I, E0 = choose_live(circs, n, kappa)
    W_tot = sum(wires(C) for C in circs)
    rest = [i for i in range(n) if i not in I]
    half = len(rest) // 2
    A_idx, B_idx = rest[:half], rest[half:]
    Nh = 2 ** half
    touched = [[gi for gi, (S, _, _) in enumerate(C[0]) if any(i in I for i in S)] for C in circs]
    nt = sum(len(T) for T in touched)
    assert nt <= E0 <= Fr(kappa * W_tot, n), (nt, E0)
    # seeds and Lemma S instances: one per circuit, coordinates = touched gates
    lems, seeds = [], []
    for j, C in enumerate(circs):
        Rj = len(touched[j]); p = nextprime(max(Rj, kk))
        lems.append(Lemma(p, kk, Rj, *lemargs))
        seeds.append(list(itertools.product(range(p), repeat=kk)))
    def xof(v, a, b):
        x = [0] * n
        for t, i in enumerate(I): x[i] = (v >> t) & 1
        for t, i in enumerate(A_idx): x[i] = (a >> t) & 1
        for t, i in enumerate(B_idx): x[i] = (b >> t) & 1
        return x
    # atoms: per circuit j, touched gate g: X_g(v,a,b) and C_g(a,b) as comparisons alpha(a) >= beta(b)
    def mu(S, wts): return sum(min(0, wts[i]) for i in S if i in I)
    buckets = {}
    for j, C in enumerate(circs):
        for g in touched[j]:
            S, wts, th = C[0][g]
            al = [sum(wts[i] * ((a >> t) & 1) for t, i in enumerate(A_idx) if i in wts) for a in range(Nh)]
            for v in range(2 ** kappa):
                vb = sum(wts[i] * ((v >> t) & 1) for t, i in enumerate(I) if i in wts)
                be = [th - vb - sum(wts[i] * ((b >> t) & 1) for t, i in enumerate(B_idx) if i in wts) for b in range(Nh)]
                buckets[("X", j, g, v)] = bucket(al, be, B)
            be = [th - mu(S, wts) - sum(wts[i] * ((b >> t) & 1) for t, i in enumerate(B_idx) if i in wts) for b in range(Nh)]
            buckets[("C", j, g)] = bucket(al, be, B)
    target = ideal = est = Fr(0); some_wrong = Fr(0); dirty = 0
    for a in range(Nh):
        for b in range(Nh):
            # exact offsets F_j(w) and checks of E2 on this column
            Fw = []
            for j, C in enumerate(circs):
                f = 0
                for g, (S, wts, th) in enumerate(C[0]):
                    col = [ltf(S, wts, th, xof(v, a, b)) for v in range(2 ** kappa)]
                    c = int(sum(wts[i] * x for i, x in enumerate(xof(0, a, b)) if i in wts and i not in I) >= th - mu(S, wts))
                    assert c == int(all(col)), "E2: C_g wrong"
                    if g not in touched[j]: assert len(set(col)) == 1, "E1: untouched gate not constant"
                    f += c
                Fw.append(f)
            for v in range(2 ** kappa):
                x = xof(v, a, b)
                vals, zs, zts = [], [], []
                isdirty = False
                for j, C in enumerate(circs):
                    Xs = [ltf(S, wts, th, x) for (S, wts, th) in C[0]]
                    N = sum(Xs)
                    z, zt = [], []
                    for g in touched[j]:
                        S, wts, th = C[0][g]
                        cg = int(sum(wts[i] * x[i] for i in S if i not in I) >= th - mu(S, wts))
                        z.append(Xs[g] ^ cg)
                        pX, sX = buckets[("X", j, g, v)]; pC, sC = buckets[("C", j, g)]
                        if pX[a] == sX[b] or pC[a] == sC[b]: isdirty = True
                        zt.append(int(sX[b] < pX[a]) ^ int(sC[b] < pC[a]))
                    assert N == Fw[j] + sum(z) and sum(z) <= len(touched[j]), "E2 decomposition"
                    s = circs[j][1]
                    vals.append(s[N]); zs.append(z); zts.append(zt)
                H = h(vals)
                target += H
                dirty += isdirty
                # E_rho over independent per-circuit seeds: distribution of each P_j
                def probs(z):
                    out = []
                    for j in range(k):
                        lem = lems[j]; s = circs[j][1]; f = Fw[j]
                        g = (lambda y, s=s, f=f: s[f + y] if f + y < len(s) else 0)
                        one = 0
                        for rho in seeds[j]:
                            hh = hvals(lem.p, rho)
                            ws = [sum(z[j][t] for t in range(len(z[j])) if hh[t] < lem.n[l]) for l in range(lem.J + 1)]
                            one += lem.evaluate(ws, g, ("off", j, f))
                        out.append(Fr(one, len(seeds[j])))
                    return out
                pt = probs(zs); pb = probs(zts) if isdirty else pt
                def eh(pr):
                    tot = Fr(0)
                    for bits in itertools.product((0, 1), repeat=k):
                        w_ = Fr(1)
                        for j, bt in enumerate(bits): w_ *= pr[j] if bt else 1 - pr[j]
                        tot += w_ * h(list(bits))
                    return tot
                ideal += eh(pt); est += eh(pb)
                # Pr_rho[some P_j != C_j(x)] <= sum_j Pr[P_j != C_j(x)]
                some_wrong += sum((1 - pt[j]) if vals[j] else pt[j] for j in range(k))
    tot = 2 ** n
    return dict(n=n, kappa=kappa, W=W_tot, touched=nt, cap=float(Fr(kappa * W_tot, n)),
                target=float(target / tot), ideal=float(ideal / tot), est=float(est / tot),
                Pwrong=float(some_wrong / tot), Pdirty=dirty / tot)

if __name__ == "__main__":
    rng = random.Random(4370)
    for trial in range(4):
        n, kappa = 10, 2
        circs = [rand_circuit(n, rng.randint(6, 12), rng) for _ in range(2)]
        h = lambda bits: bits[0] ^ bits[1]
        for lemargs, B in [((16, Fr(1)), 8), ((2, Fr(1, 10)), 8)]:
            r = run(n, kappa, circs, h, 2, lemargs, B, rng)
            ok1 = abs(r["ideal"] - r["target"]) <= r["Pwrong"] + 1e-12
            ok2 = abs(r["est"] - r["ideal"]) <= r["Pdirty"] + 1e-12
            print("trial %d lem(b,s)=%s B=%d | W=%d touched=%d cap kW/n=%.1f | target=%.4f ideal=%.4f est=%.4f | "
                  "Pwrong=%.4f Pdirty=%.4f | bounds ok: %s %s" %
                  (trial, lemargs, B, r["W"], r["touched"], r["cap"], r["target"], r["ideal"], r["est"],
                   r["Pwrong"], r["Pdirty"], ok1, ok2))
