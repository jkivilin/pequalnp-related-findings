#!/usr/bin/env python3
"""Self-contained driver (python3 -I s1.py MODE ...). Needs bin/spec and bin/union (spec.c, union.c here).
Plane spectrum of images S of the product graph G = {(x, y, x&y)} over K = GF(2^n).
An image is given by 3n letters p[3i+c] in K^3 (packed e1 | e2<<n | e3<<2n, coordinates of K in the polynomial
basis of POLY[n]). The trace-dual vectors w[a] (Tr <w[a], p[b]> = [a = b]) go to bin/spec, which returns
|S meet P| - q for every K-plane P = {v : <w, v> = 0}, labelled by the projective class of w.
MODE aligned n...   : aligned images in letter-line coordinates (letters b_k e_1, b_k e_2, b_k e_3; then the plane
                      label (c1:c2:c3) is the plan's), bases: polynomial, type-I normal (if any), two random.
MODE general n...   : random letters, three random bases, rotated aligned image (consistency), stored optima of 320.
Checks: incidence sum, union.c direct counts of all planes with ratio >= 2 equal the spectrum, and for n <= 6
identity (P): sum over s in S* of N(s) = q^-1 (sum_P |S* meet P|^2 - |S*|^2) with N counted directly."""
import sys, os, random, subprocess, itertools, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
POLY = {3: 0xb, 4: 0x13, 5: 0x25, 6: 0x43, 7: 0x83, 8: 0x11d, 9: 0x211, 10: 0x409, 11: 0x805, 12: 0x1053,
        13: 0x201b, 14: 0x4443}
TMP = os.path.join(HERE, "tmp"); os.makedirs(TMP, exist_ok=True)

class Field:
    def __init__(s, n):
        s.n = n; s.q = q = 1 << n; s.N = N = q - 1; P = POLY[n]
        s.exp = [0] * (2 * N); v = 1
        for i in range(N):
            s.exp[i] = v; v <<= 1
            if v & q: v ^= P
        assert v == 1 and len(set(s.exp[:N])) == N, "POLY not primitive"
        s.exp[N:] = s.exp[:N]; s.log = [0] * q
        for i in range(N): s.log[s.exp[i]] = i
        s.tr = [0] * q
        for e in range(1, q):
            t = 0; x = e
            for _ in range(n): t ^= x; x = s.mul(x, x)
            assert t in (0, 1); s.tr[e] = t
    def mul(s, a, b): return s.exp[s.log[a] + s.log[b]] if (a and b) else 0
    def name(s, e): return "0" if e == 0 else ("1" if e == 1 else "x^%d" % s.log[e])

def rank(vs):
    piv = {}
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)

def solve_dual(F, letters):
    """w[a] with Tr<w[a], p[b]> = [a = b]. Pairing matrix A[std][letter]; w = (A^T)^-1 e_a."""
    n = F.n; d = 3 * n; m = F.q - 1
    def pair(u, v):
        return (F.tr[F.mul(u & m, v & m)] ^ F.tr[F.mul((u >> n) & m, (v >> n) & m)] ^ F.tr[F.mul(u >> 2 * n, v >> 2 * n)])
    # rows: equations indexed by letter b: sum_std w_std * pair(std, p_b) = rhs_b
    rows = []
    for b in range(d):
        r = 0
        for a in range(d):
            if pair(1 << a, letters[b]): r |= 1 << a
        rows.append(r)
    # Gauss-Jordan on [rows | I]
    aug = [(rows[b], 1 << b) for b in range(d)]
    piv = []
    for col in range(d):
        k = next((i for i in range(len(piv), d) if (aug[i][0] >> col) & 1), None)
        assert k is not None, "letters not a basis"
        r = len(piv); aug[r], aug[k] = aug[k], aug[r]
        for i in range(d):
            if i != r and (aug[i][0] >> col) & 1: aug[i] = (aug[i][0] ^ aug[r][0], aug[i][1] ^ aug[r][1])
        piv.append(col)
    # now aug[r] = (e_{col r}, combination of equations); w[a] for letter a: solution x with rows x = e_a:
    # x = sum over std columns col of [coefficient] ... x_col = (combination r) evaluated at rhs e_a
    w = []
    for a in range(d):
        x = 0
        for r, col in enumerate(piv):
            if (aug[r][1] >> a) & 1: x |= 1 << col
        w.append(x)
    for a in range(d):
        for b in range(d): assert pair(w[a], letters[b]) == (a == b)
    return w

def lineidx(F, w):
    n, q = F.n, F.q; m = q - 1
    e1, e2, e3 = w & m, (w >> n) & m, w >> 2 * n
    div = lambda a, b: F.exp[F.log[a] - F.log[b] + F.N] if a else 0
    if e1: return div(e2, e1) * q + div(e3, e1)
    if e2: return q * q + div(e3, e2)
    return q * q + q

def line_vec(F, idx):
    n, q = F.n, F.q
    if idx < q * q: return 1 | ((idx // q) << n) | ((idx % q) << 2 * n)
    if idx < q * q + q: return (1 << n) | ((idx - q * q) << 2 * n)
    return 1 << 2 * n

def label(F, idx):
    v = line_vec(F, idx); m = F.q - 1; n = F.n
    return "(%s : %s : %s)" % (F.name(v & m), F.name((v >> n) & m), F.name(v >> 2 * n))

def spectrum(F, letters, tag):
    n, q = F.n, F.q
    w = solve_dual(F, letters)
    df = os.path.join(TMP, "dual_%s.txt" % tag); of = os.path.join(TMP, "spec_%s.bin" % tag)
    with open(df, "w") as f: f.write("\n".join("%x" % x for x in w) + "\n")
    t0 = time.time()
    subprocess.run([os.path.join(HERE, "bin", "spec"), str(n), hex(POLY[n]), df, of], check=True)
    dt = time.time() - t0
    tot = np.fromfile(of, dtype=np.int64); os.remove(of)
    assert len(tot) == q * q + q + 1
    tot += q
    assert int(tot.sum()) == (4**n - 1) * (q + 1) + len(tot), "incidence check failed"
    return tot, dt

def union_of(F, letters, idxs, tag):
    lf = os.path.join(TMP, "let_%s.txt" % tag); pf = os.path.join(TMP, "pl_%s.txt" % tag)
    with open(lf, "w") as f: f.write("\n".join("%x" % x for x in letters) + "\n")
    with open(pf, "w") as f: f.write("\n".join("%x" % line_vec(F, int(i)) for i in idxs) + "\n")
    out = subprocess.run([os.path.join(HERE, "bin", "union"), str(F.n), hex(POLY[F.n]), lf, pf], check=True,
                         capture_output=True, text=True).stdout.split("\n")
    res = [tuple(int(x) for x in l.split()) for l in out if l.strip()]
    return [r[1] for r in res], [r[2] for r in res]

def direct_identity(F, letters, tot):
    n, q = F.n, F.q; m = q - 1
    pts = np.zeros(1, dtype=np.int64)
    for i in range(n):
        c = np.array([0] + letters[3 * i: 3 * i + 3], dtype=np.int64)
        pts = (pts[:, None] ^ c[None, :]).ravel()
    assert len(np.unique(pts)) == 4**n
    pts = pts[pts != 0]; inS = np.zeros(1 << 3 * n, dtype=bool); inS[pts] = True
    ex = np.array(F.exp, dtype=np.int64); lg = np.array(F.log, dtype=np.int64)
    la = np.arange(F.N)[None, :]
    def mulall(E):
        r = ex[la + lg[np.where(E == 0, 1, E)][:, None]]
        return np.where((E == 0)[:, None], 0, r)
    img = mulall(pts & m) | (mulall((pts >> n) & m) << n) | (mulall(pts >> 2 * n) << 2 * n)
    lhs = int(inS[img].sum())
    sq = int(((tot - 1) ** 2).sum()); rhs_num = sq - (4**n - 1) ** 2
    assert rhs_num % q == 0
    return lhs, rhs_num // q

def pair_type(F, idx):
    v = line_vec(F, idx); m = F.q - 1; n = F.n
    return sum(1 for e in (v & m, (v >> n) & m, v >> 2 * n) if e == 0)     # number of zero coordinates

def report(F, letters, name, tag, extra_check=True):
    n, q = F.n, F.q
    tot, dt = spectrum(F, letters, tag)            # int64 |S meet P| per line; processed in chunks below
    L = len(tot); CH = 1 << 24
    edges = [0, 0.5, 0.75, 1.25, 1.5, 2, 4, 8, 16, 64, 1e18]
    thrs = [(2, "2"), (4, "4"), (8, "8"), (16, "16"), (n, "n"), (n * n, "n^2")]
    hist = np.zeros(len(edges) - 1, dtype=np.int64); sq_all = 0.0; sq_light = 0.0; hv = []
    for c0 in range(0, L, CH):
        R = tot[c0:c0 + CH] / q
        hist += np.histogram(R, bins=edges)[0]
        d = (R - 1) ** 2; sq_all += float(d.sum()); sq_light += float(d[R < 4].sum())
        hv.append(np.nonzero(R >= 2)[0] + c0)
        del R, d
    hv = np.concatenate(hv)
    heavy = hv[np.argsort(-tot[hv], kind="stable")]
    if len(heavy) >= 20: order = heavy
    else:
        top = np.argpartition(-tot, 20)[:20]; order = top[np.argsort(-tot[top], kind="stable")]
    cnts, uni = union_of(F, letters, heavy, tag) if len(heavy) else ([], [])
    for i, c in zip(heavy, cnts): assert c == tot[i], "direct count differs from spectrum"
    print("== n=%d %s: %d planes, spectrum %.1f s; (3/2)^n = %.2f; direct counts of the %d planes with ratio >= 2 agree"
          % (n, name, L, dt, 1.5**n, len(heavy)))
    Rh = tot[heavy] / q; pt = np.array([pair_type(F, int(i)) for i in heavy], dtype=np.int64)
    for thr, tn in thrs:
        sel = Rh >= thr; k = int(sel.sum())
        s = float(tot[heavy][sel].sum()) / 4**n
        u = uni[k - 1] / 4**n if k else 0.0
        print("   ratio >= %-3s (%5.1f): %6d planes (%d with no zero coordinate), sum of counts %.5f of 4^n, union %.5f of 4^n"
              % (tn, thr, k, int((sel & (pt == 0)).sum()), s, u))
    gen = Rh[pt == 0]
    print("   histogram [0,.5,.75,1.25,1.5,2,4,8,16,64,inf):", [int(h) for h in hist])
    print("   max ratio over planes with no zero coordinate (among ratio >= 2): %s" % ("%.3f" % gen.max() if len(gen) else "none >= 2"))
    print("   sum over planes of ratio < 4 of (ratio-1)^2, / 2^n: %.3f ; over all planes except the top 3: %.3f"
          % (sq_light / q, (sq_all - float(((tot[order[:3]] / q - 1) ** 2).sum())) / q))
    print("   top 20:", "; ".join("%s %.3f" % (label(F, int(i)), tot[i] / q) for i in order[:20]))
    if n <= 6 and extra_check:
        lhs, rhs = direct_identity(F, letters, tot)
        print("   identity (P): sum N direct = %d, plane formula = %d, %s" % (lhs, rhs, "OK" if lhs == rhs else "FAIL"))
        assert lhs == rhs
    sys.stdout.flush()
    return tot

def bases(F, rng):
    n, q = F.n, F.q
    out = [("polynomial", [F.exp[i] for i in range(n)])]
    p = n + 1
    if all(p % d for d in range(2, p)) and len({pow(2, i, p) for i in range(n)}) == n:
        out.append(("normal-I", [F.exp[(F.N // p * k) % F.N] for k in range(1, n + 1)]))
    for r in range(2):
        while True:
            b = [rng.randrange(1, q) for _ in range(n)]
            if rank(b) == n: out.append(("random%d" % r, b)); break
    return out

def three_letters(F, B1, B2, B3):
    n = F.n; L = []
    for k in range(n): L += [B1[k], B2[k] << n, B3[k] << 2 * n]
    return L

if __name__ == "__main__":
    mode = sys.argv[1]; ns = [int(a) for a in sys.argv[2:]]
    rng = random.Random(321)
    for n in ns:
        F = Field(n)
        if mode == "aligned":
            for name, B in bases(F, rng):
                report(F, three_letters(F, B, B, B), "aligned " + name, "al_%d_%s" % (n, name))
        elif mode == "general":
            q = F.q; d = 3 * n
            for r in range(2):
                while True:
                    L = [rng.randrange(1, 1 << d) for _ in range(d)]
                    if rank(L) == d: break
                report(F, L, "random letters %d" % r, "gr%d_%d" % (n, r))
            for r in range(2):
                Bs = []
                for _ in range(3):
                    while True:
                        b = [rng.randrange(1, q) for _ in range(n)]
                        if rank(b) == n: Bs.append(b); break
                report(F, three_letters(F, *Bs), "three random bases %d" % r, "tb%d_%d" % (n, r))
            # consistency: aligned polynomial in standard coordinates, and a K-linear rotation of it
            B = [F.exp[i] for i in range(n)]
            std = []
            for b in B: std += [b, b << n, b | (b << n) | (b << 2 * n)]
            t_al = report(F, three_letters(F, B, B, B), "aligned polynomial (letter-line coords)", "c0_%d" % n, False)
            t_std = report(F, std, "aligned polynomial (standard coords)", "c1_%d" % n, False)
            while True:
                phi = [[rng.randrange(q) for _ in range(3)] for _ in range(3)]
                det = 0
                for p in itertools.permutations(range(3)):
                    sg = 1
                    det ^= F.mul(F.mul(phi[0][p[0]], phi[1][p[1]]), phi[2][p[2]])
                if det: break
            m = q - 1
            ap = lambda s: sum((F.mul(phi[r][0], s & m) ^ F.mul(phi[r][1], (s >> n) & m) ^ F.mul(phi[r][2], s >> 2 * n)) << (r * n) for r in range(3))
            t_rot = report(F, [ap(s) for s in std], "aligned polynomial rotated by a random K-linear map", "c2_%d" % n, False)
            same = np.array_equal(np.sort(t_al), np.sort(t_std)) and np.array_equal(np.sort(t_al), np.sort(t_rot))
            print("   CONSISTENCY (sorted spectra of the three aligned versions equal): %s" % same); assert same
        elif mode == "stored":
            # optima of 320 num/general.py (general.out): n = 5 best and n = 6 best
            st = {5: ['0x13ca', '0x68c1', '0x5c92', '0x4b08', '0x5537', '0x4b58', '0x4582', '0x3e4b', '0x61d9', '0x6b0',
                      '0x2d01', '0x5a86', '0x1c9f', '0x1c7f', '0x5269'],
                  6: ['0xc40b', '0x747b', '0x17a5d', '0x2f6cb', '0x2688d', '0x4079', '0xf27c', '0x5517', '0x1d756',
                      '0x2685e', '0x11b51', '0x35d7d', '0x26af5', '0x48dc', '0x188a', '0x22993', '0xfb', '0x7794']}
            report(F, [int(x, 16) for x in st[n]], "320 hill-climb optimum", "st_%d" % n)
