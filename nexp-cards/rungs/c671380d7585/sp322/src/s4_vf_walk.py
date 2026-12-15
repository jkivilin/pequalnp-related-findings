#!/usr/bin/env python3
"""S4 numerics: sample primitive words with 2 < ratio <= 4 for the vanishing-flat test (s4_vc.c).

Random walk on words f of RM(r, m) with 0 < wt f <= 4M (M = 2^(m-r)), same moves as
s4_lh_search.py part B (f += 1_F, F a codim-r flat spanned mostly by points of supp f).
Every SAMPLE-th accepted word that is primitive (affine hull = F_2^m) with ratio > 2 is printed as
  m r ratio delta deg hexword
(delta = max non-trivial |Walsh coefficient| / M; bit x of hexword = f(x)).
Usage: python3 -I s4_vf_walk.py m r steps seed sample
"""
import sys
import numpy as np

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from s4_lh_search import popcount_arr, anf_degree, hull_dim, lh_delta, affine_span_flat  # noqa: E402


def main():
    m, r, steps, seed, sample = (int(a) for a in sys.argv[1:6])
    rng = np.random.default_rng(seed)
    pc = popcount_arr(m)
    s = m - r
    M = 1 << s
    N = 1 << m
    f = np.zeros(N, dtype=np.uint8)
    acc = 0
    for _ in range(steps):
        S = np.nonzero(f)[0]
        while True:
            pts = [int(S[rng.integers(S.size)]) if (S.size and rng.random() < 0.75) else int(rng.integers(N))
                   for _ in range(s + 1)]
            F, dim = affine_span_flat(pts, m)
            if dim < s:
                F, dim = affine_span_flat(pts + [int(rng.integers(N)) for _ in range(s - dim)], m)
            if dim == s:
                break
        g = f.copy()
        g[F] ^= 1
        wg, wf = int(g.sum()), int(f.sum())
        if wg == 0 or wg > 4 * M:
            continue
        if wg > wf and rng.random() > np.exp(-(wg - wf) / (0.5 * M)):
            continue
        f = g
        acc += 1
        if acc % sample or wg <= 2 * M or hull_dim(f, m) < m:
            continue
        word = int(''.join('1' if b else '0' for b in f[::-1]), 2)
        print(f"{m} {r} {wg / M:.4f} {lh_delta(f, m, r):.4f} {anf_degree(f, m, pc)} {word:x}", flush=True)


if __name__ == "__main__":
    main()
