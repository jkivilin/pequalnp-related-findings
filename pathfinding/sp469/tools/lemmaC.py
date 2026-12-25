#!/usr/bin/env python3
"""SP469: the counting inequality of NOTES.md Section 9 (Lemma C), evaluated for every number f of fixed points left by Lemmas A and B, for orders 3 and 2.
A fixed point x lies on a long block orbits and b = 7 - p*a fixed blocks. At most alpha = floor((f - 1) / 6) of those fixed blocks consist of fixed points only, so x lies on at least
b - alpha fixed blocks that contain a whole cycle. Every cycle lies in at most one fixed block, and such a block has at most c fixed points per cycle it contains (c = 4 for p = 3, c = 5 for p = 2):
so the number of incidences (fixed point, cycle-containing fixed block) is at most c * n. The number u of long orbits with a fixed point equals the sum of the a's and satisfies 6u <= 7n.
The script minimises the needed incidences over all ways to choose the a's and compares with c * n."""
def least_need(p, f):
    n = (47 - f) // p; alpha = (f - 1) // 6; U = (7 * n) // 6; best = [None]
    def rec(k, left, used, need):
        if k < 0:
            if left == 0 and (best[0] is None or need < best[0]): best[0] = need
            return
        b = 7 - p * k
        for c in range(left + 1):
            if used + c * k > U: break
            rec(k - 1, left - c, used + c * k, need + c * max(b - alpha, 0))
    rec(7 // p, f, 0, 0)
    return n, alpha, U, best[0], {2: 5, 3: 4}[p] * n
for p, fs in ((3, range(2, 30, 3)), (2, range(1, 36, 2))):
    for f in fs:
        n, alpha, U, need, cap = least_need(p, f)
        print('p=%d f=%2d cycles=%2d alpha<=%d u<=%2d least need %3d capacity %3d %s' % (p, f, n, alpha, U, need, cap, 'EXCLUDED' if need > cap else 'possible'))
