#!/usr/bin/env python3
"""Side project 246, items (1)-(4), (7)-(11): isolation by intervals, the reciprocal fingerprint
1/(alpha+z_i) over GF(2)[X]/(X^2a+X^a+1), linear Frobenius/fold circuits, Itoh-Tsujii inversion,
the w-rounding, and the explicit gate-count model.  Self-contained; run with python3 -I."""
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


# ---------------- GF(2)[X] arithmetic on Python ints ----------------
def deg(a):
    return a.bit_length() - 1


def clmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def psq(a):
    s = bin(a)[2:]
    return int("0".join(s), 2)


def pmod(a, f):
    df = deg(f)
    while a and deg(a) >= df:
        a ^= f << (deg(a) - df)
    return a


def pgcd(a, b):
    while b:
        a, b = b, pmod(a, b)
    return a


def rabin_irreducible(f):
    n = deg(f)
    X = 2

    def frob_pow(e):  # X^(2^e) mod f
        h = X
        for _ in range(e):
            h = pmod(psq(h), f)
        return h

    if frob_pow(n) != X:
        return False
    ps = [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, int(p ** .5) + 1))]
    for p in ps:
        g = frob_pow(n // p) ^ X
        if pgcd(f, g) != 1:
            return False
    return True


def trial_irreducible(f):
    n = deg(f)
    for g in range(2, 1 << (n // 2 + 1)):
        if deg(g) >= 1 and deg(g) <= n // 2 and pmod(f, g) == 0:
            return False
    return True


def phi(a):
    return (1 << (2 * a)) | (1 << a) | 1


# ---------------- (9) field, Frobenius and folding circuits ----------------
def frob_map(a, m):
    """GF(2)-linear map y -> y^(2^m) in GF(2)[X]/(X^2a+X^a+1) by exponent permutation mod 3a and folding.
    Returns list over output positions of input-position lists."""
    w = 2 * a
    out = [[] for _ in range(w)]
    p2 = pow(2, m, 3 * a)
    for l in range(w):
        e = (l * p2) % (3 * a)
        if e < w:
            out[e].append(l)
        else:
            lp = e - w
            out[a + lp].append(l)
            out[lp].append(l)
    return out


def apply_lin(mp, y):
    r = 0
    for p, src in enumerate(mp):
        bit = 0
        for l in src:
            bit ^= (y >> l) & 1
        r |= bit << p
    return r


def fold_reduce(c, a):
    """reduce a product (deg <= 4a-2) mod X^2a+X^a+1 via X^3a=1 and X^(2a+l)=X^(a+l)+X^l."""
    m3 = (1 << (3 * a)) - 1
    c = (c & m3) ^ (c >> (3 * a))
    hi = c >> (2 * a)
    c &= (1 << (2 * a)) - 1
    return c ^ (hi << a) ^ hi


def section_field():
    print("== (9) field X^2a+X^a+1, a=3^j ==")
    for j in range(0, 13):
        n = 3 ** (j + 1)
        o = 1
        x = 2 % n
        while x != 1:
            x = (x * 2) % n
            o += 1
        check(o == 2 * 3 ** j, f"ord_(3^{j+1})(2) = {o}")
    print("ord of 2 mod 3^(j+1) = 2*3^j for j=0..12: ok" if not FAIL else "")
    for j in range(0, 7):
        a = 3 ** j
        t0 = time.time()
        irr = rabin_irreducible(phi(a))
        msg = f"j={j} a={a} w={2*a}: Rabin irreducible={irr}"
        if 2 * a <= 18:
            tr = trial_irreducible(phi(a))
            msg += f", trial division={tr}"
            check(tr, f"trial irreducibility j={j}")
        check(irr, f"Rabin irreducibility j={j}")
        print(msg, f"({time.time()-t0:.1f}s)")
    # negative controls: X^2a+X^a+1 for a not a power of 3 is divisible by X^2+X+1
    for a in (2, 4, 5, 7, 10, 20):
        irr = rabin_irreducible(phi(a))
        check(not irr and pmod(phi(a), 0b111) == 0, f"negative control a={a}")
    print("negative controls a in {2,4,5,7,10,20}: Rabin says reducible (divisible by X^2+X+1): ok")
    # Frobenius circuits
    rng = random.Random(246)
    for j in range(1, 5):
        a = 3 ** j
        w = 2 * a
        f = phi(a)
        maxg = 0
        tot = 0
        for m in range(1, w):
            mp = frob_map(a, m)
            gates = sum(max(0, len(s) - 1) for s in mp)
            maxg = max(maxg, gates)
            tot += gates
            for _ in range(20):
                y = rng.getrandbits(w)
                ref = y
                for _ in range(m):
                    ref = pmod(psq(ref), f)
                check(apply_lin(mp, y) == ref, f"frobenius j={j} m={m}")
        # fold reduction of products
        for _ in range(200):
            u = rng.getrandbits(w)
            v = rng.getrandbits(w)
            c = clmul(u, v)
            check(fold_reduce(c, a) == pmod(c, f), f"fold j={j}")
        print(f"j={j} w={w}: all {w-1} Frobenius powers verified (20 random y each); XOR gates per power max {maxg}"
              f" (<= w/2 = {a}? {maxg <= a}), mean {tot/(w-1):.1f}; product fold costs {3*a-1} XORs; 200 products ok")


# ---------------- (10) Itoh-Tsujii ----------------
def field_mul(u, v, a):
    return fold_reduce(clmul(u, v), a)


def frob(y, i, a, cache):
    key = i % (2 * a * 1)
    if key not in cache:
        cache[key] = frob_map(a, i)
    return apply_lin(cache[key], y)


def it_inverse(y, a, cache):
    """T_b = y^(2^b - 1); T_(i+j) = T_i * T_j^(2^i); returns (y^-1, #mults)."""
    w = 2 * a
    n = w - 1
    bits = bin(n)[2:]
    T = y
    i = 1
    mults = 0
    for bch in bits[1:]:
        T = field_mul(T, frob(T, i, a, cache), a)  # T_(2i) = T_i * T_i^(2^i)
        i *= 2
        mults += 1
        if bch == "1":
            T = field_mul(y, frob(T, 1, a, cache), a)  # T_(1+i) = T_1 * T_i^(2^1)
            i += 1
            mults += 1
    assert i == n
    return frob(T, 1, a, cache), mults


def section_it():
    print("== (10) Itoh-Tsujii inversion ==")
    rng = random.Random(7)
    for j in range(1, 6):
        a = 3 ** j
        w = 2 * a
        f = phi(a)
        cache = {}
        n = w - 1
        expect = n.bit_length() - 1 + bin(n).count("1") - 1
        ok = True
        for _ in range(30 if j < 5 else 5):
            y = rng.getrandbits(w) or 1
            inv, mults = it_inverse(y, a, cache)
            ok &= check(field_mul(y, inv, a) == 1, f"IT inverse j={j}")
            ok &= check(mults == expect, f"IT mult count j={j}")
        # cross-check with plain Fermat on one element
        y = rng.getrandbits(w) or 1
        e = (1 << w) - 2
        r = 1
        base = y
        while e:
            if e & 1:
                r = pmod(clmul(r, base), f)
            base = pmod(psq(base), f)
            e >>= 1
        inv, _ = it_inverse(y, a, cache)
        ok &= check(r == inv, f"IT vs Fermat j={j}")
        print(f"w={w}: y*inv(y)=1 on random y, == y^(2^w-2): {ok}; {expect} multiplications"
              f" (= floor(log2(w-1)) + popcount(w-1) - 1) and as many Frobenius maps")


# ---------------- (1)-(3), (8): isolation + reciprocal fingerprint ----------------
def isolate(S, N, b):
    cur = list(S)
    pos = 0
    ivs = []
    while pos < N:
        end = pos
        classes = {0}
        while end < N and len(classes) < (1 << b):
            end += 1
            mk = (1 << (end - pos)) - 1
            classes = {}
            for m in cur:
                key = (m >> pos) & mk
                classes[key] = classes.get(key, 0) + 1
        if isinstance(classes, set):  # empty interval impossible unless pos==N
            classes = {0: len(cur)}
        chosen = min(classes, key=lambda c: (classes[c], c))
        completed = len(classes) >= (1 << b)
        ivs.append((pos, end, sorted(classes), chosen, completed, len(classes)))
        mk = (1 << (end - pos)) - 1
        cur = [m for m in cur if ((m >> pos) & mk) == chosen]
        pos = end
    return ivs, cur


W18_A = 9
W18 = 18
MOD18 = phi(W18_A)


def vmul(X, Y, w, modp):
    X = X.astype(np.uint64)
    Y = Y.astype(np.uint64)
    R = np.zeros_like(X)
    for bit in range(w):
        R ^= np.where((Y >> np.uint64(bit)) & np.uint64(1), X << np.uint64(bit), np.uint64(0))
    for d in range(2 * w - 2, w - 1, -1):
        m = (R >> np.uint64(d)) & np.uint64(1)
        R ^= m * np.uint64(modp << (d - w))
    return R


def vinv(Y, w, modp):
    e = (1 << w) - 2
    R = np.ones_like(Y, dtype=np.uint64)
    B = Y.astype(np.uint64)
    while e:
        if e & 1:
            R = vmul(R, B, w, modp)
        B = vmul(B, B, w, modp)
        e >>= 1
    return R


def images(S, ivs, cvals):
    out = {}
    for m in S:
        key = []
        for (pos, end, _, _, _, _) in ivs:
            v = 0
            for i in range(pos, end):
                if (m >> i) & 1:
                    v ^= cvals[i]
            key.append(v)
        out[m] = tuple(key)
    return out


def scalar_inv(y, a):
    return it_inverse(y, a, {})[0]


CCACHE = {}


def section_isolation():
    print("== (1)-(3), (8) isolation + reciprocal fingerprint in GF(2^18) ==")
    rng = random.Random(2024)
    A = np.arange(1 << W18, dtype=np.uint64)
    cases = []
    for k in (3, 4, 5):
        N = 1 << k
        for size in (16, 256, 4096):
            if size > (1 << N) // 2:
                continue
            cases.append((k, "random", size))
        cases.append((k, "weight<=2", None))
        cases.append((k, "clustered", None))
    for (k, kind, size) in cases:
        N = 1 << k
        b = W18 - 2 * k - 3
        if kind == "random":
            S = set()
            while len(S) < size:
                S.add(rng.getrandbits(N))
        elif kind == "weight<=2":
            S = {0} | {1 << i for i in range(N)} | {(1 << i) | (1 << j) for i in range(N) for j in range(i)}
        else:  # many masks that differ only inside a short window plus a few far bits
            base = rng.getrandbits(N)
            S = set()
            win = min(N, b + 3)
            while len(S) < min(3000, 1 << win):
                S.add(base ^ (rng.getrandbits(win) << ((N - win) // 2)) ^ (rng.getrandbits(2) << (N - 2)))
        S = sorted(S)
        ivs, surv = isolate(S, N, b)
        r = len(ivs)
        rbound = 1 + math.log2(len(S)) / b
        check(len(surv) == 1, "one survivor")
        check(r <= rbound + 1e-12, f"r bound k={k} {kind}")
        for (pos, end, cls, ch, comp, nc) in ivs:
            check(nc <= (1 << (b + 1)) - 1, "classes <= 2^(b+1)-1")
            check(comp or end == N, "incomplete only at end")
        mstar = surv[0]
        if k == 3 and kind == "random" and size == 16:
            Ct = vinv(A[:64] ^ np.uint64(5), W18, MOD18)
            check(all(int(Ct[x]) == scalar_inv(x ^ 5, W18_A) for x in range(64) if x != 5), "vinv vs IT")
        # all alpha in GF(2^18): poles and numerator roots
        z = list(range(N))
        if k not in CCACHE:
            CCACHE[k] = [vinv(A ^ np.uint64(zi), W18, MOD18) for zi in z]
        C = CCACHE[k]
        bad = np.zeros(1 << W18, dtype=bool)
        for zi in z:
            bad[zi] = True
        bound = N
        worst_root_excess = 0
        npolys = 0
        for (pos, end, cls, ch, comp, nc) in ivs:
            for c in cls:
                if c == ch:
                    continue
                d = c ^ ch
                D = [pos + i for i in range(end - pos) if (d >> i) & 1]
                ssum = np.zeros(1 << W18, dtype=np.uint64)
                for i in D:
                    ssum ^= C[i]
                roots = (ssum == 0)
                roots[z] = False  # poles are excluded separately
                nr = int(roots.sum())
                worst_root_excess = max(worst_root_excess, nr - (len(D) - 1))
                bad |= roots
                bound += len(D) - 1
                npolys += 1
        nbad = int(bad.sum())
        check(worst_root_excess <= 0, "numerator roots <= |D|-1")
        check(nbad <= bound, "bad alpha count <= bound")
        theory = N + r * (1 << (b + 1)) * N
        check(theory < (1 << W18), "theory bound < 2^w")
        # direct unique-image test on good alphas (all of them for small S, else a sample)
        good = np.nonzero(~bad)[0]
        budget = 300_000
        sample = good if len(S) * len(good) <= budget else rng.sample(list(good), max(1, budget // len(S)))
        nfail = 0
        for alpha in sample:
            alpha = int(alpha)
            cvals = [int(C[i][alpha]) for i in z]
            im = images(S, ivs, cvals)
            vs = im[mstar]
            if sum(1 for m in S if im[m] == vs) != 1:
                nfail += 1
        check(nfail == 0, f"unique image k={k} {kind}")
        # bad alphas that are not poles: does uniqueness actually fail there?
        badnp = [int(x) for x in np.nonzero(bad)[0] if int(x) >= N][:20]
        realfail = 0
        for alpha in badnp:
            cvals = [int(C[i][alpha]) for i in z]
            im = images(S, ivs, cvals)
            if sum(1 for m in S if im[m] == im[mstar]) != 1:
                realfail += 1
        rw = r * W18
        print(f"k={k} N={N} b={b} S={kind}:{len(S)}: r={r} (bound {rbound:.2f}), classes/interval="
              f"{[iv[5] for iv in ivs]}, polys={npolys}; bad alpha {nbad} (exact bound {bound}, theory {theory}, 2^w={1<<W18});"
              f" unique image on {len(sample)} good alpha: {len(sample)-nfail}/{len(sample)};"
              f" collisions at {realfail}/{len(badnp)} non-pole bad alpha; r*w={rw} <= w+log|S|*w/b="
              f"{W18 + math.log2(len(S))*W18/b:.1f}")


# ---------------- (11) w rounding ----------------
def least_w(x):
    j = 0
    while 2 * 3 ** j < x:
        j += 1
    return 2 * 3 ** j


def section_rounding():
    print("== (11) w rounding: w = least 2*3^j >= kL^2+2k+3, b = w-2k-3 ==")
    worst = 0
    for k in list(range(4, 200)) + [10 ** 3, 10 ** 4, 10 ** 5]:
        for c in (1.1, 1.5, 2, 3):
            s = int(k ** c)
            if s < 2 or s * math.log2(s) > 2.0 ** min(k, 1000):
                continue
            L = math.ceil(math.log2(s))
            w0 = k * L * L + 2 * k + 3
            w = least_w(w0)
            b = w - 2 * k - 3
            ratio = (w / b) / (1 + (2 * k + 3) / (k * L * L))
            worst = max(worst, ratio)
            check(w / b <= 1 + (2 * k + 3) / (k * L * L) + 1e-12, "w/b bound")
            check(w < 3 * w0, "w < 3 w0")
    print(f"w/b <= 1+(2k+3)/(kL^2) on the grid (max ratio to that bound {worst:.4f}); w < 3(kL^2+2k+3) always")
    for (k, c) in ((20, 1.5), (100, 1.5), (1000, 2)):
        s = int(k ** c)
        L = math.ceil(math.log2(s))
        w0 = k * L * L + 2 * k + 3
        w = least_w(w0)
        b = w - 2 * k - 3
        print(f"  k={k} s=k^{c}: kL^2+2k+3={w0}, w={w} (x{w/w0:.2f}), b={b}, w/b={w/b:.4f}")


# ---------------- (4), (7) explicit gate-count model ----------------
def karatsuba(n, memo={}):
    if n <= 16:
        return n * n + (n - 1) ** 2
    if n not in memo:
        h = (n + 1) // 2
        memo[n] = 3 * karatsuba(h) + 4 * n
    return memo[n]


def toom3(n, memo={}):
    """Toom-3 over GF(4) (points 0,1,w,w^2,inf), GF(4) elements as 2 bits; crude constant 40n per level."""
    if n <= 9:
        return 9 * n * n
    if n not in memo:
        memo[n] = 5 * toom3((n + 2) // 3) + 40 * n
    return memo[n]


def cost_ratio(k, logs, eps, mult=None, qopt=False):
    """gate count / s for the reciprocal construction at cap s = 2^logs; None if q < 1."""
    mult = mult or karatsuba
    L = math.ceil(logs)
    w = least_w(k * L * L + 2 * k + 3)
    b = w - 2 * k - 3
    r_over_s = (1 - eps) * logs / b + 2.0 ** (-logs)
    Q = L ** 3
    q = math.floor(L - 8 * math.log2(L))
    if qopt:
        best = None
        for qq in range(1, L + 1):
            v = math.ceil(Q / qq) * 2.0 ** (qq - logs) + w * (r_over_s / Q + 2.0 ** (-logs)) * (math.ceil(Q / qq) + 1)
            if best is None or v < best[0]:
                best = (v, qq)
        q = best[1]
    if q < 1:
        return None
    a = w // 2
    nm = (w - 1).bit_length() - 1 + bin(w - 1).count("1") - 1
    inv = nm * (mult(w) + (3 * a - 1) + w) + w
    rows_over_s = r_over_s / Q + 2.0 ** (-logs)
    terms = {
        "membership": r_over_s * (k + 2),
        "row/col": 2 * r_over_s,
        "subsetOR": math.ceil(Q / q) * 2.0 ** (q - logs),
        "dictionary": w * rows_over_s * (math.ceil(Q / q) + 1),
        "inverse+dot": (inv + 2 * w + k) * 2.0 ** (-logs),
    }
    return sum(terms.values()), terms


def section_cost():
    print("== (4), (7) explicit gate count of the reciprocal construction vs s (worst |S| = 2^((1-eps) s log s)) ==")
    for (mname, mult, qopt) in (("Karatsuba, q=L-8log L", karatsuba, False), ("Toom-3/GF(4), q=L-8log L", toom3, False),
                                ("Toom-3/GF(4), best q", toom3, True)):
      print(f"-- multiplier {mname}")
      for eps in (0.5, 0.1):
        for c in (1.5, 2, 3):
            found = None
            for m in range(6, 4000):
                k = 2 ** (m / 8)
                logs = c * math.log2(k)
                if logs * 2 ** 0 + math.log2(logs) > k:  # s log s <= 2^k
                    continue
                res = cost_ratio(round(k), logs, eps, mult, qopt)
                if res and res[0] <= 1:
                    found = (round(k), logs, res)
                    break
            if found:
                k, logs, (tot, terms) = found
                print(f"eps={eps} s=k^{c}: first k ~ 2^{math.log2(k):.1f} (s ~ 2^{logs:.0f}) with gates/s = {tot:.3f}; "
                      + ", ".join(f"{t}={v:.3f}" for t, v in terms.items()))
            else:
                print(f"eps={eps} s=k^{c}: no k up to 2^500 in the scan")


if __name__ == "__main__":
    t0 = time.time()
    section_field()
    section_it()
    section_rounding()
    section_cost()
    section_isolation()
    print(f"total {time.time()-t0:.0f}s; failures: {len(FAIL)}")
    print("ALL PASS" if not FAIL else "SOME CHECKS FAILED")
    sys.exit(1 if FAIL else 0)
