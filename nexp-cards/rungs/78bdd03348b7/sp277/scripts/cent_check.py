"""Centralizer dimension of polar(W) for instances W = annihilator(U) (hidden coordinates)."""
import sys, random
import f2, recover, tsys
from xlfast import W_from_U


def polar_from_set(s, N):
    M = [0] * N
    for m in s:
        if bin(m).count("1") == 2:
            i = (m & -m).bit_length() - 1
            j = m.bit_length() - 1
            M[i] |= 1 << j
            M[j] |= 1 << i
    return M


if __name__ == "__main__":
    n = int(sys.argv[1]); d = int(sys.argv[2]); want = int(sys.argv[3]); seed = int(sys.argv[4])
    only_stuck = len(sys.argv) > 5
    rng = random.Random(seed)
    found = 0
    from collections import Counter
    hist = Counter()
    while found < want:
        U = [[rng.randrange(8) for _ in range(n)] for _ in range(d)]
        if not tsys.is_valid(U, n, d):
            continue
        left = tsys.linearize(U, n, d)
        if only_stuck and not left:
            continue
        found += 1
        W = W_from_U(U, n)
        C = recover.centralizer([polar_from_set(w, 3 * n) for w in W], 3 * n)
        hist[(left > 0, len(C))] += 1
    print(f"n={n} d={d}: (t-model stuck, centralizer dim) counts:", dict(hist))
