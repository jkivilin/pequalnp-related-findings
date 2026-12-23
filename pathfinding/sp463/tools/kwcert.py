#!/usr/bin/env python3
"""SP463: independent check, by exhaustive protocol search, that "weight 0 or 3" on 4 inputs has no hazard-free formula
of depth 4, via the three-valued Karchmer-Wigderson game restricted to prime implicants x prime implicates
(Ikenmeyer-Komarath-Saurabh: hazard-free depth = communication complexity of that game; cited, not re-proved here).
Own code (written after seeing that an independent protocol search had been done for the literature check; not a copy). No solver. python3 -I.
Rows: prime implicants (ternary vectors forcing value 1), columns: prime implicates (forcing 0). A rectangle is
monochromatic if one coordinate is definite and opposite in every row/column pair. A protocol of depth d splits rows
or columns. Then shrink the column set greedily to a small certificate that still needs depth 5."""
import itertools
from functools import lru_cache
n = 4; S = {0, 3}
f = lambda x: int(sum(x) in S)
tern = list(itertools.product((0, 1, 2), repeat=n))            # 2 = undetermined
def forced(a):
    vals = {f(r) for r in itertools.product(*[(0, 1) if c == 2 else (c,) for c in a])}
    return vals.pop() if len(vals) == 1 else None
def below(a, b): return all(x == 2 or x == y for x, y in zip(a, b))   # a is less determined than b
def primes(L): return [a for a in L if not any(b != a and below(b, a) for b in L)]
ROWS = primes([a for a in tern if forced(a) == 1]); COLS = primes([a for a in tern if forced(a) == 0])
def solve(rows, cols, depth):
    M = [[frozenset(c for c in range(n) if a[c] != 2 and b[c] != 2 and a[c] != b[c]) for b in cols] for a in rows]
    assert all(M[i][j] for i in range(len(rows)) for j in range(len(cols)))       # every pair has an answer
    @lru_cache(None)
    def can(ra, rb, d):
        common = None
        for i in ra:
            for j in rb:
                common = M[i][j] if common is None else common & M[i][j]
                if not common: break
            if common is not None and not common: break
        if common: return True
        if d == 0: return False
        for side, other, isrow in ((ra, rb, True), (rb, ra, False)):
            items = list(side)
            if len(items) < 2: continue
            first, rest = items[0], items[1:]
            for k in range(1 << len(rest)):
                s1 = frozenset([first] + [rest[t] for t in range(len(rest)) if k >> t & 1]); s2 = side - s1
                if not s2: continue
                if isrow:
                    if can(s1, other, d - 1) and can(s2, other, d - 1): return True
                else:
                    if can(other, s1, d - 1) and can(other, s2, d - 1): return True
        return False
    return can(frozenset(range(len(rows))), frozenset(range(len(cols))), depth)
show = lambda a: ''.join('01*'[c] for c in a)
print('prime implicants (%d):' % len(ROWS), ' '.join(show(a) for a in ROWS))
print('prime implicates (%d):' % len(COLS), ' '.join(show(a) for a in COLS))
print('full game: depth 4 protocol exists:', solve(ROWS, COLS, 4), '| depth 5 protocol exists:', solve(ROWS, COLS, 5))
cols = list(COLS)
for c in list(cols):                                             # greedy shrink of the column set
    trial = [x for x in cols if x != c]
    if trial and not solve(ROWS, trial, 4): cols = trial
print('certificate: %d rows x %d columns still without a depth-4 protocol' % (len(ROWS), len(cols)))
print('  columns:', ' '.join(show(a) for a in cols))
print('  depth 5 suffices on the certificate:', solve(ROWS, cols, 5))
