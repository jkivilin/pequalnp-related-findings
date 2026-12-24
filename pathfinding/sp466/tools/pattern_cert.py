#!/usr/bin/env python3
"""SP466: a much smaller certificate for "f6 has monotone depth >= 5".
Facts used [by hand]: for monotone P, Q <= f:  P OR Q = f  iff every minimal true point of f is a true point of P or of Q;
for monotone P, Q >= f:  P AND Q = f  iff every maximal false point of f is a false point of P or of Q (a monotone function vanishing on all maximal false points of f
vanishes on all false points of f). So only the PATTERN of a depth-3 function on the minimal true points (for the OR case) or on the maximal false points (AND case) matters.
Certificate: the set PiOr of patterns of all depth-<=3 monotone functions below f, and PiAnd of those above f. Check: no two patterns in PiOr cover all minimal true points;
no two patterns in PiAnd are disjoint on the maximal false points... (for AND: P, Q both true at a maximal false point x is forbidden, so the sets of maximal false points
where P is TRUE and where Q is TRUE must be disjoint.) Memory: small arrays. Run under fate."""
import numpy as np, itertools
f = 0xe8a8e800e8888000
tp = [m for m in range(64) if (f >> m) & 1]; fp = [m for m in range(64) if not (f >> m) & 1]
mins = [m for m in tp if not any(o != m and (o & m) == o for o in tp)]          # minimal true points
maxs = [m for m in fp if not any(o != m and (o | m) == o for o in fp)]          # maximal false points
print('minimal true points:', len(mins), '| maximal false points:', len(maxs))
var = [sum(1 << t for t in range(64) if (t >> i) & 1) for i in range(6)]
S = np.unique(np.array([0, 0xFFFFFFFFFFFFFFFF] + var, dtype=np.uint64)); sizes = [len(S)]
for d in (1, 2, 3):
    S = np.unique(np.concatenate([S, (S[:, None] & S[None, :]).ravel(), (S[:, None] | S[None, :]).ravel()])); sizes.append(len(S))
print('monotone depth <= 0..3:', sizes)
F = np.uint64(f)
below = [int(a) for a in S[(S & ~F) == 0]]; above = [int(a) for a in S[(S | F) == S]]
pat = lambda a, pts: sum(((a >> m) & 1) << k for k, m in enumerate(pts))
PiOr = sorted({pat(a, mins) for a in below}); PiAnd = sorted({pat(a, maxs) for a in above})
full = (1 << len(mins)) - 1
bad_or = [(p, q) for p in PiOr for q in PiOr if (p | q) == full]
bad_and = [(p, q) for p in PiAnd for q in PiAnd if (p & q) == 0]
print('functions below f:', len(below), 'distinct patterns on the minimal true points:', len(PiOr), '| pairs covering everything:', len(bad_or))
print('functions above f:', len(above), 'distinct patterns on the maximal false points:', len(PiAnd), '| disjoint pairs:', len(bad_and))
print('pair tests in the certificate:', len(PiOr) ** 2 + len(PiAnd) ** 2, '(instead of', len(below) ** 2 + len(above) ** 2, ')')
print('CERTIFICATE VALID (monotone depth >= 5)' if not bad_or and not bad_and else 'CERTIFICATE FAILS')
