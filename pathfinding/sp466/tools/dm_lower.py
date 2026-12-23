#!/usr/bin/env python3
"""SP466: D(f) >= 4 for f = 0xe8a8e800e8888000 WITHOUT a solver and without any 5-variable table: build all functions of 6 variables with a De Morgan formula of
depth at most 2 (closure from the 12 literals and 2 constants), then check that f is not among those of depth <= 3, i.e. f is not a function of depth <= 2 and
not the AND or OR of two functions of depth <= 2. Memory: a few thousand 64-bit integers. Run under fate."""
import numpy as np
f = np.uint64(0xe8a8e800e8888000); FULL = np.uint64(0xFFFFFFFFFFFFFFFF)
var = [sum(1 << t for t in range(64) if (t >> i) & 1) for i in range(6)]
S = np.unique(np.array([0, 0xFFFFFFFFFFFFFFFF] + var + [v ^ 0xFFFFFFFFFFFFFFFF for v in var], dtype=np.uint64))
for d in (1, 2):
    S = np.unique(np.concatenate([S, (S[:, None] & S[None, :]).ravel(), (S[:, None] | S[None, :]).ravel()]))
    print('functions of 6 variables with De Morgan depth <=', d, ':', len(S))
in2 = bool(np.any(S == f))
hit = bool(np.any((S[:, None] & S[None, :]) == f) or np.any((S[:, None] | S[None, :]) == f))
print('f has depth <= 2:', in2, '| f is the AND or OR of two functions of depth <= 2:', hit, '| hence D(f)', '<= 3' if (in2 or hit) else '>= 4')
