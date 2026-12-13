#!/usr/bin/env python3
"""Side project 246, items (12)-(19): exhaustive search over circuits on k inputs with l gates over the full
binary basis.  Self-contained; run with python3 -I sp246_circ.py [sections].

Normal form: every gate is one of AND, a&~b, ~a&b, OR, XOR applied to two distinct earlier nodes, so every node
is 0 at x = 0.  Any circuit over all 16 binary gate types converts gate by gate (pushing negations into the
successors) into a normal circuit with no more gates computing f or ~f.  Constant and projection gates never
occur in a minimum circuit.  Parity, moments, slice and cube parities (cubes of dimension >= 1) are invariant
under f -> ~f for k >= 2, so testing normal circuits is complete.

Pruning: gates compute pairwise distinct non-constant functions; adjacent independent gates are ordered by truth
table (bubble-sort argument: every DAG has such an order); every node except the output is used ('dangling'
count).  With all_inputs=True all k inputs must be used."""
import itertools
import math
import random
import sys
import time

import numpy as np

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg)
    return cond


def inputs_tt(k):
    N = 1 << k
    return [sum(1 << x for x in range(N) if (x >> i) & 1) for i in range(k)]


def enum_circuits(k, l, visit, all_inputs=True):
    N = 1 << k
    M = (1 << N) - 1
    inp = inputs_tt(k)
    tts = inp + [0] * l
    fan = [0] * (k + l)
    ga = [0] * l
    gb = [0] * l
    gop = [0] * l
    seen = set(inp)
    seen.add(0)
    count = [0]

    def rec(m, d):
        n = k + m
        R = l - m
        if R == 0:
            count[0] += 1
            visit(tts, fan, ga, gb, gop)
            return
        cmin = d - R + 1
        if m > 0:
            last = n - 1
            lt = tts[last]
        else:
            last = -1
            lt = -1
        for bi in range(1, n):
            tb = tts[bi]
            db = 1 if (fan[bi] == 0 and (bi >= k or all_inputs)) else 0
            adj = bi == last
            nb = tb ^ M
            for ai in range(bi):
                da = 1 if (fan[ai] == 0 and (ai >= k or all_inputs)) else 0
                c = da + db
                if c < cmin:
                    continue
                ta = tts[ai]
                opv = 0
                for t in (ta & tb, ta & nb, tb & (ta ^ M), ta | tb, ta ^ tb):
                    if t not in seen and (adj or t > lt):
                        tts[n] = t
                        seen.add(t)
                        fan[ai] += 1
                        fan[bi] += 1
                        ga[m] = ai
                        gb[m] = bi
                        gop[m] = opv
                        rec(m + 1, d + 1 - c)
                        fan[ai] -= 1
                        fan[bi] -= 1
                        seen.discard(t)
                    opv += 1

    if l == 0:
        return 0
    rec(0, k if all_inputs else 0)
    return count[0]


# ---------------- (12) restriction tables ----------------
def complexity_table(mmax, lmax):
    """CN[m][tt] = min normal size of tt on m inputs depending on all of them (for sizes <= lmax[m])."""
    CN = {0: {0: 0}, 1: {0b10: 0}}
    for m in range(2, mmax + 1):
        CN[m] = {}
        for l in range(m - 1, lmax[m] + 1):
            def visit(tts, fan, ga, gb, gop, D=CN[m], l=l, m=m):
                f = tts[m + l - 1]
                if f not in D:
                    D[f] = l
            enum_circuits(m, l, visit)
    return CN


def essential(f, k):
    inp = inputs_tt(k)
    M = (1 << (1 << k)) - 1
    out = []
    for i in range(k):
        s = 1 << i
        if ((f & inp[i]) >> s) != (f & (M ^ inp[i])):
            out.append(i)
    return out


def project(f, k, D):
    g = 0
    for y in range(1 << len(D)):
        x = 0
        for p, i in enumerate(D):
            if (y >> p) & 1:
                x |= 1 << i
        g |= ((f >> x) & 1) << y
    return g


def ctab_for(t, CN):
    Mt = (1 << (1 << t)) - 1
    tab = np.full(1 << (1 << t), 99, dtype=np.int16)
    for h in range(1 << (1 << t)):
        hn = h ^ Mt if h & 1 else h
        D = essential(hn, t)
        g = project(hn, t, D)
        tab[h] = CN[len(D)].get(g, 99)
    return tab


def section_restrict(results, jobs=((4, 5),)):
    print("== (12) gate elimination: restriction of an odd-parity f with l gates to t free vars has <= l-(k-t) gates ==")
    t0 = time.time()
    CN = complexity_table(4, {2: 3, 3: 6, 4: 5})
    ess3 = [h for h in range(0, 256, 2) if len(essential(h, 3)) == 3]
    print(f"complexity tables: m=2: {len(CN[2])} fns, m=3: {len(CN[3])} fns (max size {max(CN[3].values())}), "
          f"m=4: {len(CN[4])} fns with size<=5  ({time.time()-t0:.0f}s)")
    check(all(h in CN[3] for h in ess3), f"all {len(ess3)} essential 3-var normal functions have size <= 6")
    tabs = {t: ctab_for(t, CN) for t in range(1, 5)}
    for k, lmax in jobs:
        fmin = {}
        for l in range(k - 1, lmax + 1):
            def visit(tts, fan, ga, gb, gop, l=l):
                f = tts[k + l - 1]
                if f.bit_count() & 1 and f not in fmin:
                    fmin[f] = l
            enum_circuits(k, l, visit)
        fs = sorted(fmin)
        N = 1 << k
        F = np.array([[(f >> x) & 1 for x in range(N)] for f in fs], dtype=np.int64)
        L = np.array([fmin[f] for f in fs], dtype=np.int64)
        worst = -99
        nchk = 0
        tight = 0
        for t in range(1, k):
            for G in itertools.combinations(range(k), k - t):
                free = [i for i in range(k) if i not in G]
                for rho in range(1 << (k - t)):
                    base = 0
                    for p, i in enumerate(G):
                        if (rho >> p) & 1:
                            base |= 1 << i
                    idx = []
                    for y in range(1 << t):
                        x = base
                        for p, i in enumerate(free):
                            if (y >> p) & 1:
                                x |= 1 << i
                        idx.append(x)
                    H = F[:, idx] @ (1 << np.arange(1 << t, dtype=np.int64))
                    C = tabs[t][H]
                    slack = C - (L - (k - t))
                    worst = max(worst, int(slack.max()))
                    tight += int((slack == 0).sum())
                    nchk += len(fs)
        check(worst <= 0, f"(12) k={k}")
        print(f"k={k}: {len(fs)} odd-parity functions with size <= {lmax}; {nchk} (f, restriction) pairs; "
              f"max of C(restriction) - (l_min - (k-t)) = {worst} (must be <= 0); tight pairs {tight}")


# ---------------- (15), (16), (19) ----------------
def covering_ok(k, fam):
    """fam: list of (G fixed set, b).  Every distinct i,j,u and b: some cube fixes i at b, leaves j,u free."""
    for i, j, u in itertools.permutations(range(k), 3):
        for b in (0, 1):
            if not any(bb == b and i in G and j not in G and u not in G for (G, bb) in fam):
                return False
    return True


_INP = {}


def cube_tt(k, G, b):
    if k not in _INP:
        _INP[k] = inputs_tt(k)
    M = (1 << (1 << k)) - 1
    t = M
    for i in G:
        t &= _INP[k][i] if b else M ^ _INP[k][i]
    return t


def gf2_rank(vecs):
    rows = list(vecs)
    rank = 0
    while rows:
        p = max(rows)
        rows.remove(p)
        if p == 0:
            continue
        rank += 1
        hb = p.bit_length() - 1
        rows = [r ^ p if (r >> hb) & 1 else r for r in rows]
    return rank


def design_family6():
    trip = list(itertools.combinations(range(6), 3))
    for blocks in itertools.combinations(range(20), 10):
        cnt = {}
        for bi in blocks:
            for pr in itertools.combinations(trip[bi], 2):
                cnt[pr] = cnt.get(pr, 0) + 1
        if len(cnt) == 15 and all(v == 2 for v in cnt.values()):
            fam = []
            for bi, F in enumerate(trip):
                G = tuple(i for i in range(6) if i not in F)
                fam.append((G, 0 if bi in blocks else 1))
            return fam
    return None


def families(k):
    fams = {}
    if k in (4, 5, 6):
        fams["single@0+co-pair@1"] = [((i,), 0) for i in range(k)] + \
            [(tuple(sorted(set(range(k)) - set(p))), 1) for p in itertools.combinations(range(k), 2)]
        fams["single@1+co-pair@0"] = [((i,), 1) for i in range(k)] + \
            [(tuple(sorted(set(range(k)) - set(p))), 0) for p in itertools.combinations(range(k), 2)]
    if k == 6:
        fams["half-size 2-(6,3,2) design"] = design_family6()
    return fams


def section_moments(k, lmax, fams, lmin=None):
    """(15) slice/moment structure, (16) W <= max(e+2,2e), case-B lemma, (19) cube-family conditions."""
    inp = inputs_tt(k)
    M = (1 << (1 << k)) - 1
    famtt = {}
    for name, fam in fams.items():
        ok = covering_ok(k, fam)
        cubes = [cube_tt(k, G, b) for (G, b) in fam]
        rk = gf2_rank(cubes + [M])
        check(ok, f"covering {name}")
        check(rk == len(cubes) + 1, f"independent {name}")
        famtt[name] = cubes
        print(f"k={k} family {name}: {len(cubes)} cubes + full cube, covering={ok}, rank={rk}/{len(cubes)+1}")
    for l in range(lmin if lmin else k - 1, lmax + 1):
        e = l - k + 1
        st = dict(n=0, even=0, maxW=0, exW=None, viol16=0, slices=0, maxt=0, viol15=0, maxpriv=0, viol15s=0,
                  caseB=0, caseBmaxW=0, violB=0)
        sat = {name: 0 for name in famtt}
        satex = {}
        t0 = time.time()

        def visit(tts, fan, ga, gb, gop):
            st["n"] += 1
            f = tts[k + l - 1]
            if f.bit_count() & 1:
                for name, cubes in famtt.items():
                    if all((f & c).bit_count() & 1 for c in cubes):
                        sat[name] += 1
                        satex.setdefault(name, (f, list(zip(ga, gb, gop))))
                return
            st["even"] += 1
            mom = [(f & inp[i]).bit_count() & 1 for i in range(k)]
            W = sum(mom)
            if W > st["maxW"]:
                st["maxW"] = W
                st["exW"] = (f, list(zip(ga, gb, gop)))
            if W > max(e + 2, 2 * e):
                st["viol16"] += 1
            # (15): selector z with both slices odd <=> m_z = 1 (total even)
            for z in range(k):
                if mom[z]:
                    st["slices"] += 1
                    marked = [i for i in range(k) if i != z and mom[i]]
                    tcount = len(marked)
                    priv = sum(1 for i in marked if fan[i] == 1)
                    st["maxt"] = max(st["maxt"], tcount)
                    st["maxpriv"] = max(st["maxpriv"], priv)
                    if tcount > 3 * e + 1:
                        st["viol15"] += 1
                    if priv > 2 * e + 1:
                        st["viol15s"] += 1
            # case-B lemma of (16): all inputs essential, no marked private input enters an XOR first gate => W <= 2e
            if W >= 2:
                for i in range(k):
                    if ((f & inp[i]) >> (1 << i)) == (f & (M ^ inp[i])):
                        return
                for i in range(k):
                    if mom[i] and fan[i] == 1:
                        for g in range(l):
                            if ga[g] == i or gb[g] == i:
                                if gop[g] == 4:
                                    return
                                break
                st["caseB"] += 1
                st["caseBmaxW"] = max(st["caseBmaxW"], W)
                if W > 2 * e:
                    st["violB"] += 1

        n = enum_circuits(k, l, visit)
        check(st["viol16"] == 0, f"(16) k={k} l={l}")
        check(st["viol15"] == 0 and st["viol15s"] == 0, f"(15) k={k} l={l}")
        check(st["violB"] == 0, f"(16 case B) k={k} l={l}")
        claim19 = 2 * l >= 3 * k - 2
        for name in famtt:
            check(claim19 or sat[name] == 0, f"(19) k={k} l={l} {name}")
        print(f"k={k} l={l} e={e}: {n} circuits ({time.time()-t0:.0f}s); even parity {st['even']}; "
              f"max W {st['maxW']} vs bound max(e+2,2e)={max(e+2,2*e)} viol {st['viol16']}; "
              f"(15) selector cases {st['slices']}, max t {st['maxt']} (<=3e+1={3*e+1}), max marked private "
              f"{st['maxpriv']} (<=2e+1={2*e+1}), viol {st['viol15']+st['viol15s']}; case-B circuits {st['caseB']} "
              f"max W {st['caseBmaxW']} (<=2e={2*e}) viol {st['violB']}; (19) satisfying circuits "
              + ", ".join(f"{nm}: {sat[nm]}" for nm in famtt) + f" (theorem needs l >= {math.ceil(1.5*k-1)})")
        for nm, ex in satex.items():
            print(f"   first satisfying circuit for {nm}: f={ex[0]:#x} gates(a,b,op)={ex[1]}")
        if st["exW"] and st["maxW"] >= max(e + 2, 2 * e):
            print(f"   tight example: f={st['exW'][0]:#x} gates={st['exW'][1]}")


# ---------------- (17) cycle example ----------------
def section_cycle():
    print("== (17) cycle example f = prod_i (1 + x_i (y_i | y_(i+1))) on C_a ==")
    for a in (3, 4, 5, 6, 9):
        k = 2 * a
        inp = inputs_tt(k) if k <= 12 else None
        N = 1 << k
        M = (1 << N) - 1
        if inp is None:
            # bit-parallel input tables for k=18 via repetition patterns
            inp = []
            for i in range(k):
                blk = ((1 << (1 << i)) - 1) << (1 << i)
                period = 1 << (i + 1)
                pat = 0
                reps = N // period
                # build by doubling
                pat = blk
                width = period
                while width < N:
                    pat |= pat << width
                    width *= 2
                inp.append(pat & M)
        X = inp[:a]
        Y = inp[a:]
        gates = 0
        fac = []
        for i in range(a):
            o = Y[i] | Y[(i + 1) % a]
            gates += 1
            fac.append(M ^ (X[i] & o))  # NAND
            gates += 1
        f = fac[0]
        for i in range(1, a):
            f &= fac[i]
            gates += 1
        par = f.bit_count() & 1
        mom = [(f & inp[i]).bit_count() & 1 for i in range(k)]
        W = sum(mom)
        e = gates - k + 1
        # independent formula check for small a
        if a <= 6:
            g = 0
            for x in range(N):
                xs = [(x >> i) & 1 for i in range(a)]
                ys = [(x >> (a + i)) & 1 for i in range(a)]
                v = all(not (xs[i] and (ys[i] or ys[(i + 1) % a])) for i in range(a))
                g |= int(v) << x
            check(g == f, f"cycle formula a={a}")
        if a % 3 == 0:
            check(par == 0 and W == 2 * a and gates == 3 * a - 1, f"cycle a={a}")
        print(f"a={a}: k={k}, gates={gates} (3a-1={3*a-1}), e={e}, total parity={par}, W={W} (2a={2*a}), "
              f"moments x: {''.join(map(str, mom[:a]))} y: {''.join(map(str, mom[a:]))}")


# ---------------- (19) upper bound for half-size families (mine) ----------------
def section_upper(k=16, seed=5):
    print(f"== (19) upper bound (mine): f = [x in {{0,1,z}}] with 2k-3 gates satisfies a random half-size family, k={k} ==")
    rng = random.Random(seed)
    half = k // 2
    fam = []
    Fs = set()
    unc = {(i, j, u, b) for i, j, u in itertools.permutations(range(k), 3) for b in (0, 1)}
    while unc:
        F = tuple(sorted(rng.sample(range(k), half)))
        if F in Fs:
            continue
        Fs.add(F)
        G = tuple(i for i in range(k) if i not in F)
        b = rng.randrange(2)
        fam.append((G, b))
        unc = {(i, j, u, bb) for (i, j, u, bb) in unc if not (bb == b and i in G and j in F and u in F)}
    cov = covering_ok(k, fam)
    while True:
        z = rng.getrandbits(k)
        if all(len({(z >> i) & 1 for i in G}) == 2 for (G, b) in fam) and 0 < z < (1 << k) - 1:
            break
    N = 1 << k
    M = (1 << N) - 1
    inp = inputs_tt(k)
    A = [i for i in range(k) if not (z >> i) & 1]
    B = [i for i in range(k) if (z >> i) & 1]
    gates = 0
    terms = []
    for S in (A, B):
        for p in range(len(S) - 1):
            terms.append(M ^ (inp[S[p]] ^ inp[S[p + 1]]))  # XNOR
            gates += 1
    terms.append(M ^ (inp[A[0]] & (M ^ inp[B[0]])))  # not (x_a and not x_b)
    gates += 1
    f = terms[0]
    for t in terms[1:]:
        f &= t
        gates += 1
    target = (1 << 0) | (1 << ((1 << k) - 1)) | (1 << z)
    check(f == target, "upper-bound circuit computes [x in {0,1,z}]")
    ok = (f.bit_count() & 1) == 1 and all((f & cube_tt(k, G, b)).bit_count() & 1 for (G, b) in fam)
    check(ok and cov and gates == 2 * k - 3, "upper bound construction")
    print(f"family: {len(fam)} distinct half-size cubes, covering={cov}; z={z:0{k}b}; circuit gates={gates} (2k-3={2*k-3}); "
          f"odd parity on full cube and all {len(fam)} cubes: {ok}")


def section_family():
    print("== (18) random half-size covering families: size until covering vs union bound ==")
    for k in (16, 32, 64):
        m = k // 2
        p = 0.5 * (m / k) * ((m - 1) / (k - 1)) * ((k - m) / (k - 2))
        T = 2 * k * (k - 1) * (k - 2)
        Mub = math.ceil(math.log(2 * T) / -math.log(1 - p))
        sizes = []
        for seed in range(3):
            rng = random.Random(1000 * k + seed)
            # uncovered tuples as bitsets per (i, b): pairs {j,u} still needed
            need = {(i, b): {(j, u) for j in range(k) for u in range(j + 1, k) if i not in (j, u)}
                    for i in range(k) for b in (0, 1)}
            left = sum(len(v) for v in need.values())
            Fs = set()
            while left:
                F = tuple(sorted(rng.sample(range(k), m)))
                if F in Fs:
                    continue
                Fs.add(F)
                b = rng.randrange(2)
                Fset = set(F)
                for i in range(k):
                    if i in Fset:
                        continue
                    S = need[(i, b)]
                    rm = {pr for pr in S if pr[0] in Fset and pr[1] in Fset}
                    S -= rm
                    left -= len(rm)
            sizes.append(len(Fs))
        print(f"k={k}: per-cube success prob {p:.4f}, union bound M={Mub} (= {Mub/math.log2(k):.1f} log2 k);"
              f" random families covered after {sizes} cubes")


if __name__ == "__main__":
    which = sys.argv[1:] or ["cycle", "upper", "restrict", "mom4", "mom5"]
    T0 = time.time()
    results = {}
    for w in which:
        if w == "cycle":
            section_cycle()
        elif w == "upper":
            section_upper()
        elif w == "family":
            section_family()
        elif w == "restrict":
            section_restrict(results)
        elif w == "restrict5":
            section_restrict(results, ((4, 5), (5, 6)))
        elif w == "mom3":
            section_moments(3, 4, {})
        elif w == "mom4":
            section_moments(4, 6, families(4))
        elif w == "mom5":
            section_moments(5, 6, families(5))
        elif w == "mom5x":
            section_moments(5, 7, families(5), lmin=7)
        elif w == "mom6":
            section_moments(6, 7, families(6))
        print(f"[{w} done at {time.time()-T0:.0f}s]", flush=True)
    print(f"failures: {len(FAIL)}")
    print("ALL PASS" if not FAIL else "SOME CHECKS FAILED")
    sys.exit(1 if FAIL else 0)
