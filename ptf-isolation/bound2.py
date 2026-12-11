"""Two size thresholds against the cap floor(2^k/(64k)) (exact integers).
(1) D(k): the largest degree d for which the threshold circuit of bound.py (m_d monomials of degree <= d, weights
    m^(m/2)) is under the cap.  Every degree-t fibre that contains a strict PTF of degree <= D(k) is hit.
(2) S(k): the largest number s of ones for which a DNF with s terms, s (k - 1) + (s - 1) gates, is under the cap.  The
    number of ones is the degree-0 moment, so every fibre with at most S(k) ones (or at most S(k) zeros in Z, when Z
    is the whole cube) is hit."""
import math
def G(k, d):
    m = sum(math.comb(k, e) for e in range(d + 1)); L = (m - 1).bit_length()
    W = -((-m * math.ceil(math.log2(m) * 2**20)) // (2 * 2**20)) + 1
    return (m - k - 1) + m * W + 5 * m * (W + L) + 2 * (W + L)
print('k: t, D(k), log2 S(k), k - log2 S(k)')
for k in (64, 84, 100, 128, 200, 256, 512, 1024):
    cap = 2**k // (64 * k); t = (k - 1).bit_length(); D = -1
    for d in range(0, k + 1):
        if G(k, d) <= cap: D = d
        else: break
    S = (cap + 1) // k
    print(f'{k}: t={t}, D={D}, log2 S = {math.log2(S):.1f}, k - log2 S = {k - math.log2(S):.1f}')
