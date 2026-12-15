"""Brute-force check of the rank4.py encoding on random 5x5 patterns."""
import random, sys
from pysat.formula import IDPool
from pysat.solvers import Solver
import rank4
N, K_, E_ = 5, 1, 0
EDGES = list(range(2, 12))
pool, cls = IDPool(), []
X = lambda r, c, l: pool.id(("x", r, c, l))
for r in range(N):
    for c in range(N):
        cls.append([X(r, c, l) for l in range(12)])
        for a in range(12):
            for b in range(a + 1, 12):
                cls.append([-X(r, c, a), -X(r, c, b)])
rank4.add_rank_full(cls, pool, X, N, K_, EDGES)
S = Solver(name="cd15", bootstrap_with=cls)
rng = random.Random(7)
agree = tot = 0
st = {True: 0, False: 0}
for it in range(int(sys.argv[1])):
    pk, pe = rng.random(), rng.random()
    labs = rng.sample(EDGES, rng.randint(1, 10))
    pat = [[K_ if rng.random() < pk else E_ if rng.random() < pe else rng.choice(labs)
            for c in range(N)] for r in range(N)]
    want = rank4.brute(pat, N, K_, EDGES)
    got = S.solve(assumptions=[X(r, c, pat[r][c]) for r in range(N) for c in range(N)])
    st[want] += 1
    agree += want == got
    tot += 1
print("rank4 encoding: %d/%d agree (brute true %d, false %d)" % (agree, tot, st[True], st[False]))
