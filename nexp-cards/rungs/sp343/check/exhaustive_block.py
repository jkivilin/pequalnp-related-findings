# Exhaustive check of the per-block bound L_{1,j}(u) <= (2/sin^2(pi/m)) C(w,j) (1-|E u|)
import itertools, math
import numpy as np
def run(m, w):
    A = 2/math.sin(math.pi/m)**2; z = np.exp(2j*math.pi/m); n = 1 << w
    H = np.array([[(-1)**bin(S & x).count('1') for x in range(n)] for S in range(n)]) / n
    pc = np.array([bin(S).count('1') for S in range(n)])
    worst = 0.0
    for h in itertools.product(range(m), repeat=n):
        u = z**np.array(h); hat = H @ u; gap = 1 - abs(u.mean())
        for j in range(1, w+1):
            Lj = np.abs(hat[pc == j]).sum()
            if Lj > 1e-12:
                worst = max(worst, Lj/(A*math.comb(w, j)*gap))
    return worst
for m, w in [(2, 3), (3, 2), (3, 3), (6, 2), (2, 4)]:
    print(m, w, run(m, w))
