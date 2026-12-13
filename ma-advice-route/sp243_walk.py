# Side project 243: toy exact checks for posts 20353447 / 20353494.
# (1) Yuan-Ding Lemma 9 bound for sums of shifted reciprocals over GF(2^n):
#     |sum_{x not a pole} (-1)^Tr(sum_i 1/(x+s_i))| <= (2l-2) 2^{n/2} + 1   (l distinct shifts)
# (2) Gaussian comparison + Wick count (N = 16, all 2^16 sign vectors exactly):
#     E_sign tr((AA^T)^k) <= (pi/2)^k E_gauss tr((AA^T)^k) <= (pi/2)^k (2k-1)!! N^{1-k} <= N (pi k/N)^k
# (3) fiber transfer for F = (-1)^Tr(1/x): E_x tr((AA^T)^k) on x+V vs independent signs on V.
import itertools, math, sys
import numpy as np
FAIL = []
def check(name, c):
    if not c:
        FAIL.append(name); print("FAIL", name, flush=True)
POLY = {6: 0x43, 7: 0x83, 8: 0x11D, 9: 0x211, 10: 0x409, 11: 0x805, 12: 0x1053, 13: 0x201B, 14: 0x4443}
def field(n):
    poly = POLY[n]; q = 1 << n
    def mul(a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a & q: a ^= poly
        return r
    # find a generator; fails if poly is reducible
    for g in range(2, q):
        exp = [1] * (q - 1); x = 1
        for i in range(1, q - 1):
            x = mul(x, g); exp[i] = x
            if x == 1: break
        else:
            if mul(exp[-1], g) == 1: break
    else:
        raise SystemExit("no generator for n=%d" % n)
    log = [0] * q
    for i, e in enumerate(exp): log[e] = i
    inv = np.zeros(q, dtype=np.int64)
    for z in range(1, q): inv[z] = exp[(-log[z]) % (q - 1)]
    check("field n=%d: z*inv(z)=1" % n, all(mul(z, int(inv[z])) == 1 for z in range(1, q)))
    # trace: linear; Tr(z) = parity(z & tmask)
    def tr_elem(z):
        s, y = 0, z
        for _ in range(n):
            s ^= y; y = mul(y, y)
        return s
    trv = [tr_elem(1 << i) for i in range(n)]
    check("trace in F2 (n=%d)" % n, all(v in (0, 1) for v in trv))
    tmask = sum(1 << i for i in range(n) if trv[i])
    zs = np.arange(q)
    tr = np.array([bin(z & tmask).count('1') & 1 for z in range(q)], dtype=np.int64)
    return q, inv, tr, mul
rng = np.random.default_rng(243)
print("== (1) Lemma 9 bound for shifted reciprocal sums ==")
worst = 0.0; tested = 0
for n in range(6, 15):
    q, inv, tr, mul = field(n)
    xs = np.arange(q)
    sets = []
    for l in range(1, 9):
        for _ in range(150):
            sets.append(tuple(rng.choice(q, size=l, replace=False)))
    if n <= 10:  # exhaustive l=2 up to translation
        sets += [(0, s) for s in range(1, q)]
    if n <= 7:   # exhaustive l=3 up to translation
        sets += [(0, s, t) for s in range(1, q) for t in range(s + 1, q)]
    for S in sets:
        l = len(S)
        acc = np.zeros(q, dtype=np.int64); pole = np.zeros(q, dtype=bool)
        for s in S:
            acc ^= inv[xs ^ s]; pole |= (xs ^ s) == 0
        signs = 1 - 2 * tr[acc]
        val = abs(int(signs[~pole].sum()))           # rational function, poles excluded
        full = abs(int(signs.sum()))                  # with the 1/0 = 0 convention
        b = (2 * l - 2) * 2 ** (n / 2) + 1
        check("Lemma 9 n=%d S=%s" % (n, S), val <= b + 1e-9)
        check("sign product n=%d S=%s" % (n, S), full <= b + 2 * l + 1e-9)
        worst = max(worst, val / b); tested += 1
print("tested %d shift sets (n = 6..14, l = 1..8; exhaustive l=2 for n<=10, l=3 for n<=7); max |sum|/bound = %.4f" % (tested, worst))

print("== (2) Gaussian comparison and Wick count, N = 16 ==")
n0 = 4; N = 1 << n0
Hd = np.array([[(-1) ** bin(u & x).count('1') for x in range(N)] for u in range(N)], dtype=np.float64)
eps = np.array(list(itertools.product((1.0, -1.0), repeat=N)))          # all 2^16 sign vectors
Fh = eps @ Hd.T / N                                                     # normalized Walsh, shape (65536, 16)
UV = np.array([[u ^ v for v in range(N)] for u in range(N)])
def normalize(W):
    s = max((W ** 2).sum(1).max(), (W ** 2).sum(0).max())
    return W / math.sqrt(s)
masks = {"ones/sqrtN": np.ones((N, N)) / math.sqrt(N), "identity": np.eye(N),
         "random": normalize(rng.standard_normal((N, N))), "random sparse": normalize(rng.standard_normal((N, N)) * (rng.random((N, N)) < 0.3)),
         "block 8x8": normalize(np.kron(np.array([[1, 0], [0, 0]]), np.ones((8, 8))))}
def pairings(lst):
    if not lst:
        yield []; return
    a = lst[0]
    for i in range(1, len(lst)):
        for rest in pairings(lst[1:i] + lst[i + 1:]):
            yield [(a, lst[i])] + rest
for name, W in masks.items():
    A = W[None, :, :] * Fh[:, UV]                                       # (65536, 16, 16)
    B = A @ A.transpose(0, 2, 1)
    Bk = np.broadcast_to(np.eye(N), B.shape).copy()
    out = []
    for k in (1, 2, 3):
        Bk = Bk @ B
        esign = float(np.trace(Bk, axis1=1, axis2=2).mean())
        # exact Gaussian moment by Wick: walk u0 v1 u1 v2 ... with steps (u_{i-1},v_i), (u_i,v_i)
        steps = 2 * k
        gsum = 0.0
        idx = np.indices((N,) * steps, dtype=np.int16).reshape(steps, -1)               # u0,v1,u1,v2,...,v_k (u_k=u0)
        verts = [idx[i] for i in range(steps)] + [idx[0]]
        # step s connects verts[s] and verts[s+1]; row/col orientation alternates
        lab = [verts[s] ^ verts[s + 1] for s in range(steps)]
        wts = [W[verts[s], verts[s + 1]] if s % 2 == 0 else W[verts[s + 1], verts[s]] for s in range(steps)]
        prodw = np.prod(wts, axis=0)
        for P in pairings(list(range(steps))):
            mask = np.ones(prodw.shape, dtype=bool)
            for a, b in P: mask &= lab[a] == lab[b]
            gsum += float(prodw[mask].sum())
        egauss = gsum / N ** k
        dfact = math.prod(range(1, 2 * k, 2))
        c1 = esign <= (math.pi / 2) ** k * egauss + 1e-12
        c2 = egauss <= dfact * N ** (1 - k) + 1e-12
        c3 = (math.pi / 2) ** k * dfact * N ** (1 - k) <= N * (math.pi * k / N) ** k
        check("comparison %s k=%d" % (name, k), c1 and c2 and c3)
        out.append("k=%d sign %.3e gauss %.3e wick %.3e final %.3e" % (k, esign, egauss, dfact * N ** (1 - k), N * (math.pi * k / N) ** k))
    print(name + ": " + "; ".join(out))

print("== (3) fiber transfer, F = (-1)^Tr(1/x), n = 14, V = first m coordinates ==")
n = 14; q, inv, tr, mul = field(n)
Fsign = 1 - 2 * tr[inv]
for m in (3, 4):
    Dm = 1 << m
    Hm = np.array([[(-1) ** bin(u & y).count('1') for y in range(Dm)] for u in range(Dm)], dtype=np.float64)
    UVm = np.array([[u ^ v for v in range(Dm)] for u in range(Dm)])
    Wm = normalize(rng.standard_normal((Dm, Dm)))   # ones/sqrt(D) is degenerate (A ~ diag(F)/sqrt(D))
    xs = np.arange(q)
    fib = Fsign[(xs[:, None] ^ np.arange(Dm)[None, :])].astype(np.float64)   # (q, D)
    epsm = np.array(list(itertools.product((1.0, -1.0), repeat=Dm)))
    for k in (1, 2, 3):
        def moment(signs):
            Fh_ = signs @ Hm.T / Dm
            A_ = Wm[None] * Fh_[:, UVm]
            B_ = A_ @ A_.transpose(0, 2, 1)
            return float(np.trace(np.linalg.matrix_power(B_, k), axis1=1, axis2=2).mean())
        ex, ei = moment(fib), moment(epsm)
        # max |E_x prod_{y in S} F(x+y)| over nonempty S subset V with |S| <= 2k (odd-multiplicity sets)
        mx = 0.0
        for l in range(1, min(2 * k, Dm) + 1):
            for S in itertools.combinations(range(Dm), l):
                v = np.ones(q)
                for s in S: v = v * Fsign[xs ^ s]
                mx = max(mx, abs(v.mean()))
        print("m=%d k=%d: E_fibers %.6e  E_indep %.6e  diff %.2e  max sign-product %.2e  bound D^k*max %.2e" %
              (m, k, ex, ei, abs(ex - ei), mx, Dm ** k * mx))
        check("transfer m=%d k=%d" % (m, k), abs(ex - ei) <= Dm ** k * mx + 1e-12)
print("ALL PASS" if not FAIL else "FAILURES: %d" % len(FAIL))
sys.exit(0 if not FAIL else 1)
