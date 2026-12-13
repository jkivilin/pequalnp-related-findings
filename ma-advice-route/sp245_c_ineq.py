#!/usr/bin/env python3
"""Side project 245, script c: the numerical inequalities of post 20354266, decided exactly.

Logs are rigorous intervals (atanh series in 300-bit fixed point with directed rounding and a
tail bound); probabilities are exact rationals; L(x) < 0 is also decided by integer powers.
Sections:
  [A] 3 <= m < 64: code-lemma price d, B, first inequality I1, L(x) (interval + integer powers,
      exact p and mu, and the post's 1e-6 rounding), the post's log bound (< .998 claim).
  [B] m >= 64: every constant in the chain, the final display, the truncation base.
  [C] (mine) direct rigorous B, I1, L(.66) for 64 <= m <= MSCAN.
  [D] (mine, float) decay-rate illustration.
"""
import sys
import math
from fractions import Fraction as F

Q = 300
ONE = 1 << Q


def _atanh_fixed(Ulo, Uhi, N=70):
    """Bounds (scaled by 2^Q) of atanh on [Ulo, Uhi]/2^Q, 0 <= Ulo <= Uhi < 2^Q/2."""
    U2 = (Ulo * Ulo) >> Q
    pw = Ulo
    S = 0
    for i in range(N):
        S += pw // (2 * i + 1)
        pw = (pw * U2) >> Q
    lo = S
    U2 = -((-(Uhi * Uhi)) >> Q)
    pw = Uhi
    S = 0
    for i in range(N):
        S += -((-pw) // (2 * i + 1))
        pw = -((-(pw * U2)) >> Q)
    tail = -((-(pw << Q)) // ((2 * N + 1) * (ONE - U2)))
    hi = S + tail
    return lo, hi


def _atanh_frac(u):
    """Bounds (scaled) of atanh(u), u Fraction, |u| < 1/2."""
    neg = u < 0
    a = -u if neg else u
    num = a.numerator << Q
    Ulo = num // a.denominator
    Uhi = -((-num) // a.denominator)
    lo, hi = _atanh_fixed(Ulo, Uhi)
    return (-hi, -lo) if neg else (lo, hi)


_l = _atanh_frac(F(1, 3))
LN2 = (F(2 * _l[0], ONE), F(2 * _l[1], ONE))


def ln_iv(x):
    x = F(x)
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    r = x / F(2) ** k
    while r > F(4, 3):
        r /= 2
        k += 1
    while r < F(2, 3):
        r *= 2
        k -= 1
    lo, hi = _atanh_frac((r - 1) / (r + 1))
    lo = F(2 * lo, ONE)
    hi = F(2 * hi, ONE)
    if k >= 0:
        return (lo + k * LN2[0], hi + k * LN2[1])
    return (lo + k * LN2[1], hi + k * LN2[0])


def div_pos(iv, c):
    a, b = iv
    lo = a / c[1] if a >= 0 else a / c[0]
    hi = b / c[0] if b >= 0 else b / c[1]
    return (lo, hi)


def log2_iv(x):
    return div_pos(ln_iv(x), LN2)


def add(*ivs):
    return (sum(i[0] for i in ivs), sum(i[1] for i in ivs))


def scale(c, iv):
    c = F(c)
    return (c * iv[0], c * iv[1]) if c >= 0 else (c * iv[1], c * iv[0])


def p_closed(m):
    r = F(1)
    for i in range(1, m + 1, 2):
        r *= 1 - F(1, 2 ** i)
    return r


def q_closed(m, t):
    r = p_closed(m - t)
    for i in range(1, t + 1):
        r *= (1 - F(1, 2 ** (m - i + 1))) / (2 ** i - 1)
    return r


def Dk(m, k):
    return m + 1 if k == 2 else k * m - k * (k - 1) // 2


def post_log2_bound(z):
    """The post's bound log2(1/(1-z)) <= (z + z^2/(2(1-z)))/.693 (valid since ln 2 > .693)."""
    z = F(z)
    return (z + z * z / (2 * (1 - z))) / F(693, 1000)


def check(name, ok, results):
    results.append((name, ok))
    return ok


def x_of(m):
    if m <= 4:
        return F(3, 4)
    if m <= 8:
        return F(67, 100)
    return F(16, 25)


def d_of(m):
    return F(12, 5) if m == 3 else m - F(3, 4)


def L_iv(m, x, d, p, mu_iv):
    """Rigorous interval of L(x); mu_iv = (mu_lo, mu_hi); closed form
    2^L = m^x (m-1)^(1-x) p^y (x-y)^(x-y) / ((1-y)^(1-y) x^x mu)."""
    y = 1 / d
    parts = [scale(x, log2_iv(m)), scale(1 - x, log2_iv(m - 1)), scale(y, log2_iv(p)),
             scale(x - y, log2_iv(x - y)), scale(-(1 - y), log2_iv(1 - y)), scale(-x, log2_iv(x))]
    lmu = (log2_iv(mu_iv[0])[0], log2_iv(mu_iv[1])[1])
    s = add(*parts)
    return (s[0] - lmu[1], s[1] - lmu[0])


def L_intpow(m, x, d, p, mu):
    """Decide L(x) < 0 by integer powers: with x = X/Qd, y = Y/Qd,
    m^X (m-1)^(Qd-X) p^Y (X-Y)^(X-Y) Qd^Qd < (Qd-Y)^(Qd-Y) X^X mu^Qd."""
    y = 1 / d
    Qd = math.lcm(x.denominator, y.denominator)
    X = int(x * Qd)
    Y = int(y * Qd)
    lhs = (m ** X) * ((m - 1) ** (Qd - X)) * (p.numerator ** Y) * ((X - Y) ** (X - Y)) * (Qd ** Qd) \
        * (mu.denominator ** Qd)
    rhs = ((Qd - Y) ** (Qd - Y)) * (X ** X) * (mu.numerator ** Qd) * (p.denominator ** Y)
    return lhs < rhs, Qd


def section_A(results):
    print("[A] 3 <= m < 64")
    worst_I1 = (F(0), None)
    worst_I1_post = (F(0), None)
    worst_L = (F(-10), None)
    hdr = "m   x     d      codegap   B_hi      I1_hi     I1_post   L_hi        intpow(exact) intpow(1e-6) Qd"
    print(hdr)
    for m in range(3, 64):
        x, d = x_of(m), d_of(m)
        p = p_closed(m)
        q = [q_closed(m, t) for t in range(m + 1)]
        # p_j = Pr[rank >= j] = sum_{t <= m-j} q_t
        pj = {j: sum(q[:m - j + 1]) for j in range(1, m + 1)}
        assert pj[m] == p
        mu = sum(pj.values())
        assert mu == sum((m - t) * q[t] for t in range(m + 1))
        # code-lemma price: d > (m-1) + log2(1 + 2^-m/p), decided by integer powers
        g = 1 + F(1, 2 ** m) / p
        if m == 3:
            ok_code = g ** 5 < 4          # 2^(.4) > g  <=>  4 > g^5
        else:
            ok_code = g ** 4 < 2          # 2^(.25) > g
        check(f"A m={m} code price", ok_code, results)
        codegap = d - (m - 1) - log2_iv(g)[1]
        # prices
        c_hi = {}
        c_post = {}
        for j in range(1, m):
            k = m - j + 1
            c_hi[j] = Dk(m, k) * log2_iv(1 / pj[j])[1]
            c_post[j] = Dk(m, k) * post_log2_bound(1 - pj[j])
        B_hi = max(sum(c_hi[j] for j in range(1, r + 1)) / r for r in range(1, m))
        B_post = max(sum(c_post[j] for j in range(1, r + 1)) / r for r in range(1, m))
        check(f"A m={m} B<d", B_hi < d, results)
        I1 = x * d / m + (1 - x / m) * B_hi
        I1p = x * d / m + (1 - x / m) * B_post
        check(f"A m={m} I1<1", I1 < 1, results)
        check(f"A m={m} I1(post log bound)<.998", I1p < F(998, 1000), results)
        if I1 > worst_I1[0]:
            worst_I1 = (I1, m)
        if I1p > worst_I1_post[0]:
            worst_I1_post = (I1p, m)
        Lv = L_iv(m, x, d, p, (mu, mu))
        check(f"A m={m} L<0 interval", Lv[1] < 0, results)
        if Lv[1] > worst_L[0]:
            worst_L = (Lv[1], m)
        ok_ip, Qd = L_intpow(m, x, d, p, mu)
        check(f"A m={m} L<0 intpow exact", ok_ip, results)
        # the post's variant: p rounded up, mu rounded down to multiples of 1e-6
        pr = F(-((-p.numerator * 10 ** 6) // p.denominator), 10 ** 6)
        mur = F((mu.numerator * 10 ** 6) // mu.denominator, 10 ** 6)
        ok_ip2, _ = L_intpow(m, x, d, pr, mur)
        check(f"A m={m} L<0 intpow rounded", ok_ip2, results)
        # y < x and d <= m (L decreasing on [x,1])
        check(f"A m={m} y<x, d<m", 1 / d < x and d < m, results)
        print(f"{m:<3} {float(x):<5} {float(d):<6} {float(codegap):.5f}  {float(B_hi):.6f}  {float(I1):.6f}  "
              f"{float(I1p):.6f}  {float(Lv[1]):+.6e}  {ok_ip}          {ok_ip2}         {Qd}")
    print(f"max I1 (rigorous) = {float(worst_I1[0]):.6f} at m={worst_I1[1]}; "
          f"max I1 (post's log bound) = {float(worst_I1_post[0]):.6f} at m={worst_I1_post[1]}; "
          f"max L upper = {float(worst_L[0]):.6e} at m={worst_L[1]}")


def section_B(results):
    print("[B] m >= 64 chain")
    r31 = F(1, 31)
    p63 = p_closed(63)
    # p(m) for m >= 64 lies in [p63 * (1 - sum_{odd i>=65} 2^-i), p63]
    p_inf_lo = p63 * (1 - F(4, 3) * F(1, 2 ** 65))
    print(f"p(63) = {float(p63):.9f}; p(m), m>=64, in [{float(p_inf_lo):.9f}, {float(p63):.9f}]")
    check("B .4 < p < .42", F(2, 5) < p_inf_lo and p63 < F(42, 100), results)
    # nullity masses: q1 = p(m-1)(1-2^-m) <= p63 ; q_t/q_{t-1} <= 1/(2^t-1)
    check("B q1<=.42, q2<=.14, q3<=.02, q4<=1/750",
          p63 < F(42, 100) and F(42, 100) / 3 == F(14, 100) and F(14, 100) / 7 == F(2, 100)
          and F(2, 100) / 15 == F(1, 750), results)
    # E nullity bound: .42 + 2(.14) + 3(.02) + 4/750 + sum_{s>=1} (4+s)(1/750) 31^-s
    geo = r31 / (1 - r31)
    sgeo = r31 / (1 - r31) ** 2
    Enull = F(42, 100) + 2 * F(14, 100) + 3 * F(2, 100) + F(4, 750) + F(1, 750) * (4 * geo + sgeo)
    print(f"E[nullity] <= {float(Enull):.6f}")
    check("B E nullity < .77 (mu > m - .77)", Enull < F(77, 100), results)
    tail4 = F(1, 750) * (1 + geo)
    tail3 = F(2, 100) + tail4
    tail2 = F(14, 100) + tail3
    print(f"tails: tau2 <= {float(tail2):.6f}, tau3 <= {float(tail3):.6f}, tau4 <= {float(tail4):.7f}")
    check("B tails < .162, .0215, .0014",
          tail2 < F(162, 1000) and tail3 < F(215, 10000) and tail4 < F(14, 10000), results)
    # k >= 3 price sum / m: sum_k k * LB(tau_k), with tau_3 <= .0215, tau_4 <= .0014,
    # tau_k <= .0014 * 31^(4-k) (k >= 5); LB(t) = (t + t^2/(2(1-t)))/.693
    s = 3 * post_log2_bound(F(215, 10000)) + 4 * post_log2_bound(F(14, 10000))
    # k >= 5: LB(t) <= t (1 + t/(2(1-t)))/.693 <= t * c5 with t <= .0014/31
    t5 = F(14, 10000) / 31
    c5 = (1 + t5 / (2 * (1 - t5))) / F(693, 1000)
    # sum_{k>=5} k .0014 31^(4-k) = .0014 * sum_{s>=1} (4+s) 31^-s
    s5 = c5 * F(14, 10000) * (4 * geo + sgeo)
    s += s5
    print(f"k>=3 price sum / m <= {float(s):.6f} (post: < .104)")
    check("B k>=3 sum < .104 m", s < F(104, 1000), results)
    s_exactlog_hi = 3 * log2_iv(1 / (1 - F(215, 10000)))[1] + 4 * log2_iv(1 / (1 - F(14, 10000)))[1] + s5
    print(f"  same with exact logs <= {float(s_exactlog_hi):.6f}")
    # k = 2: (m+1) log2(1/(1-.162)) + .104 m < .37 (m-1)
    a_post = post_log2_bound(F(162, 1000))
    a_ex = log2_iv(1 / (1 - F(162, 1000)))
    print(f"k=2 log factor: post bound {float(a_post):.6f}, exact [{float(a_ex[0]):.6f}, {float(a_ex[1]):.6f}]")
    for label, a in (("post log bound", a_post), ("exact log", a_ex[1])):
        lhs64 = 65 * a + F(104, 1000) * 64
        rhs64 = F(37, 100) * 63
        slope = F(37, 100) - F(104, 1000) - a
        mmin = (F(37, 100) + a) / slope
        ok = lhs64 < rhs64 and slope > 0
        print(f"  k=2 step with {label}: at m=64 {float(lhs64):.5f} vs .37*63 = {float(rhs64):.5f} -> "
              f"{'holds' if ok else 'FAILS'}; holds for all m > {float(mmin):.3f}")
        check(f"B k=2 step at m=64 ({label})", ok, results)
    # shorter prefixes: .104m / r <= .208 for r >= m/2; tiny for r < m/2
    tiny = 64 ** 2 * F(14, 10000) * F(1, 31) ** 28 / F(69, 100)
    check("B prefix bounds (.208 and tiny)", F(208, 1000) < F(37, 100) and tiny < F(37, 100), results)
    # I1 for m >= 64: .66 * .91 + .37 < 1
    check("B I1 < .9706", F(66, 100) * F(91, 100) + F(37, 100) < 1, results)
    # truncation base: e = floor(.9m); 2e+2-m > .8m; eta <= exp(-.18m) < .001 at m = 64
    okb = all(2 * ((9 * m) // 10) + 2 - m > F(8, 10) * m for m in range(64, 5000))
    check("B 2e+2-m > .8m (m<5000; general by e > .9m-1)", okb, results)
    lnthousandth = ln_iv(F(1, 1000))
    check("B exp(-.18*64) < .001", -F(18, 100) * 64 < lnthousandth[0], results)
    # exact Bin(m,1/2) tail at 2e+2-m vs exp(-.18 m), m = 64..400
    okt = True
    worst = 0.0
    for m in range(64, 401):
        e = (9 * m) // 10
        thr = 2 * e + 2 - m
        tail = F(sum(math.comb(m, i) for i in range(thr, m + 1)), 2 ** m)
        # tail <= exp(-.18m)  <=>  ln(tail) <= -.18m
        if not (ln_iv(tail)[1] <= -F(18, 100) * m):
            okt = False
        worst = max(worst, float(tail) * math.exp(0.18 * m))
    check("B exact binomial tail <= exp(-.18m), 64<=m<=400", okt, results)
    print(f"  exact tail / exp(-.18m) max over 64..400: {worst:.3e}")
    # price .91m: e + (m-e) log2(1 + eta/p) with eta <= .001, p > .4
    lg = log2_iv(1 + F(1, 1000) / F(4, 10))[1]
    okp = all((9 * m) // 10 + (m - (9 * m) // 10) * lg < F(91, 100) * m for m in range(64, 5000))
    okp &= (F(1, 10) * lg < F(1, 100))  # asymptotic slope: .9m + (.1m+1) lg < .91m
    check("B full-rank price < .91m", okp, results)
    print(f"  log2(1+.001/.4) <= {float(lg):.6f}")
    # final display at m: exp(.77/(1-.77/m) - .34) (.42/(.66 - 1/(.91m)))^(1/.91) < .973
    def disp_ln(m):
        a = F(77, 100) / (1 - F(77, 100) / m) - F(34, 100)
        r = F(42, 100) / (F(66, 100) - 1 / (F(91, 100) * m))
        lr = ln_iv(r)
        return (a + lr[0] / F(91, 100), a + lr[1] / F(91, 100))
    ln973 = ln_iv(F(973, 1000))
    dl = disp_ln(64)
    print(f"  final display at m=64: [{math.exp(float(dl[0])):.6f}, {math.exp(float(dl[1])):.6f}] (claim < .973)")
    check("B final display < .973 at m=64", dl[1] < ln973[0], results)
    okmono = all(disp_ln(m + 1)[1] < disp_ln(m)[0] for m in range(64, 400))
    check("B final display decreasing (64..400; both factors monotone)", okmono, results)
    # (mine) verify the display bounds 2^(m L(.66)) via the closed form inequalities
    # (x-y)^(x-y)/(x^x (1-y)^(1-y)) <= (x-y)^(-y) is (1-y/x)^x <= (1-y)^(1-y): checked symbolically in DONE.


def section_C(results, MSCAN):
    print(f"[C] (mine) direct rigorous B, I1, L(.66) for 64 <= m <= {MSCAN}")
    KX = 12
    worstB = (F(0), None)
    worstL = (F(-1), None)
    worstI = (F(0), None)
    for m in range(64, MSCAN + 1):
        q = [q_closed(m, t) for t in range(KX + 1)]
        # tail beyond KX: q_t <= q_KX * prod 1/(2^s-1)
        rr = F(1, 2 ** (KX + 1) - 1)
        tailq = q[KX] * rr / (1 - rr)                      # >= sum_{t>KX} q_t
        tailtq = q[KX] * (KX * rr / (1 - rr) + rr / (1 - rr) ** 2)  # >= sum_{t>KX} t q_t
        Enull_hi = sum(t * q[t] for t in range(KX + 1)) + tailtq
        mu_lo = m - Enull_hi
        p = q[0]
        # tau_k = Pr[nullity >= k] = 1 - p_{m-k+1}
        tau = {}
        for k in range(2, KX + 1):
            tau[k] = sum(q[k:]) + tailq
        c = {}
        for k in range(2, KX + 1):
            c[k] = Dk(m, k) * log2_iv(1 / (1 - tau[k]))[1]
        # k > KX: D_k log2(1/(1-tau)) <= m^2 tau/((1-tau) ln2), tau_k <= q_KX rr^(k-KX)/(1-rr)
        tK = q[KX] * rr / (1 - rr)
        T = F(m * m) * tK / (1 - tK) / LN2[0] / (1 - rr)
        prefix = []
        for r in range(m - KX + 1, m):
            kmin = m - r + 1
            prefix.append((T + sum(c[k] for k in range(kmin, KX + 1))) / r)
        B_hi = max(prefix + [T])
        x, d = F(66, 100), F(91, 100) * m
        I1 = x * d / m + (1 - x / m) * B_hi
        Lv = L_iv(m, x, d, p, (mu_lo, F(m)))
        ok = B_hi < F(37, 100) and I1 < 1 and Lv[1] < 0
        check(f"C m={m}", ok, results)
        if B_hi > worstB[0]:
            worstB = (B_hi, m)
        if I1 > worstI[0]:
            worstI = (I1, m)
        if Lv[1] > worstL[0]:
            worstL = (Lv[1], m)
        if m in (64, 65, 80, 128, 256, MSCAN):
            print(f"  m={m}: B <= {float(B_hi):.6f}, I1 <= {float(I1):.6f}, L(.66) <= {float(Lv[1]):+.4e}, "
                  f"m*L <= {float(m * Lv[1]):+.5f}, mu >= m - {float(m - mu_lo):.6f}")
    print(f"  worst: B {float(worstB[0]):.6f} (m={worstB[1]}), I1 {float(worstI[0]):.6f} (m={worstI[1]}), "
          f"L {float(worstL[0]):+.4e} (m={worstL[1]})")


def section_D():
    print("[D] (mine, float) per-block rates: I1 margin, |L(x)|, code-lemma slack, Cramer-type low-layer rate")
    for m in (3, 4, 5, 8, 9, 16, 32, 63, 64, 128):
        if m < 64:
            x, d = float(x_of(m)), float(d_of(m))
            e = m - 1
            eta = 2.0 ** -m
        else:
            x, d = 0.66, 0.91 * m
            e = (9 * m) // 10
            eta = math.exp(-0.18 * m)
        pj = {}
        q = [float(q_closed(m, t)) for t in range(min(m, 14) + 1)]
        for j in range(1, m + 1):
            k = m - j + 1
            pj[j] = 1 - sum(q[k:]) if k < len(q) else 1.0
        c = {j: (Dk(m, m - j + 1) * -math.log2(pj[j]) if pj[j] < 1 else 0.0) for j in range(1, m)}
        B = max(sum(c[j] for j in range(1, r + 1)) / r for r in range(1, m))
        I1 = x * d / m + (1 - x / m) * B
        p = pj[m]
        mu = sum(pj.values())
        y = 1 / d
        L = (x * math.log2(m) + (1 - x) * math.log2(m - 1) - math.log2(mu) + y * math.log2(p)
             + (x - y) * math.log2(x - y) - (1 - y) * math.log2(1 - y) - x * math.log2(x))
        gap = d - (e + (m - e) * math.log2(1 + eta / p))
        # per-block variance of the price at the worst low input (x b full blocks, rest rank m-1)
        full = [c[j] for j in range(1, m)] + [d]
        low = [c[j] for j in range(1, m)]
        mf, ml = sum(full) / m, sum(low) / (m - 1)
        vf = sum(v * v for v in full) / m - mf ** 2
        vl = sum(v * v for v in low) / (m - 1) - ml ** 2
        var = x * vf + (1 - x) * vl
        margin = 1 - (x * mf + (1 - x) * ml)
        cramer = margin ** 2 / (2 * var) / math.log(2)
        print(f"  m={m:<4} 1-I1={1 - I1:.4f}  L(x)={L:+.5f}  code slack d-bound={gap:.4f} "
              f"(per full block, bits; /(m-e)={gap / (m - e):.4f})  low-layer rate ~{cramer:.2e} bits/block")


def section_E():
    """(mine, float) m = 2 is outside the post: D_2 = m+1 = 2m-1 gives no saving there. With the
    shifted-diagonal base (e = 1, eta = 1/4, p = 1/2) the code price is d > 1 + log2(3/2)."""
    m, p, mu = 2, 0.5, 11 / 8
    B = 3 * math.log2(8 / 7)
    best = None
    for dd in (1.585, 1.6, 1.7, 2.0):
        y = 1 / dd
        xmax = (1 - B) / (dd / m - B / m)  # I1 < 1  <=>  x < xmax
        def L(x):
            return (x * math.log2(m) - math.log2(mu) + y * math.log2(p) + (x - y) * math.log2(x - y)
                    - (1 - y) * math.log2(1 - y) - x * math.log2(x))
        xs = [y + (1 - y) * i / 10000 for i in range(1, 10001)]
        xneed = min([x for x in xs if L(x) < 0] or [float('inf')])
        print(f"[E] m=2, d={dd}: I1<1 needs x < {xmax:.4f}; L(x)<0 needs x > {xneed:.4f}; "
              f"L(xmax) = {L(min(xmax, 1.0)):+.4f} -> {'gap' if xneed >= xmax else 'window'}")


def main():
    MSCAN = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    print(f"ln2 in [{float(LN2[0])!r}, {float(LN2[1])!r}], width {float(LN2[1] - LN2[0]):.1e}; "
          f".693 < ln2: {F(693, 1000) < LN2[0]}")
    results = []
    check("ln2 > .693", F(693, 1000) < LN2[0], results)
    section_A(results)
    section_B(results)
    section_C(results, MSCAN)
    section_D()
    section_E()
    fails = [n for n, ok in results if not ok]
    print(f"checks: {len(results) - len(fails)}/{len(results)} pass")
    for n in fails:
        print("  FAIL:", n)


if __name__ == "__main__":
    main()
