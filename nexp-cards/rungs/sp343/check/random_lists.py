# Card 1, point 2: for i.i.d. uniform lists, every pair of y-rows has, averaged over the z-list,
# at least s/5 coordinates on which [a_i(y) >= b_i(z)] is not constant across the pair.
import numpy as np, sys
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
for (N, s, W) in [(256, 400, 1), (256, 1000, 1), (256, 400, 50)]:
    A = rng.integers(0, W+1, size=(N, s)); B = rng.integers(0, W+1, size=(N, s))
    # fraction of z with b in (min,max] per coordinate value pair: precompute cdf of B per coordinate
    worst = 1e9
    for y in range(N):
        lo = np.minimum(A[y], A[y+1:]); hi = np.maximum(A[y], A[y+1:])
        # average over z of #coords with lo < b <= hi
        cnt = np.zeros(lo.shape[0])
        for i in range(s):
            col = np.sort(B[:, i])
            f = (np.searchsorted(col, hi[:, i], side='right') - np.searchsorted(col, lo[:, i], side='right')) / N
            cnt += f
        if cnt.size: worst = min(worst, cnt.min())
    print(N, s, W, 'min over pairs of avg nonconstant coords / s =', round(worst/s, 3))
