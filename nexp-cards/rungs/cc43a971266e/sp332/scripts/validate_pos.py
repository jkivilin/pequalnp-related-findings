#!/usr/bin/env python3
"""Validate the positive-condition encoding shared by sc_sat.py / n2_sat.py:
for random 5x5 patterns, SAT(pattern as assumptions) == brute force
'every good set T has a permutation with labels in T or K using all of T'."""
import itertools, random, sys
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import checker as ck
N, E_, K_ = 5, 0, 1
pool, cls = IDPool(), []
X = lambda r, c, l: pool.id(("x", r, c, l))
for r in range(N):
    for c in range(N):
        lits = [X(r, c, l) for l in range(12)]
        cls.append(lits)
        cls += CardEnc.atmost(lits, 1, vpool=pool, encoding=EncType.pairwise).clauses
perms = list(itertools.permutations(range(N)))
for ti, T in enumerate(ck.MATCHINGS + ck.TRIANGLES):   # same code as n2_sat.py
    allowed = [K_] + [2 + k for k in T]
    ys = []
    for pi, s in enumerate(perms):
        y = pool.id(("y", ti, pi))
        ys.append(y)
        for r in range(N):
            cls.append([-y] + [X(r, s[r], l) for l in allowed])
        for k in T:
            cls.append([-y] + [X(r, s[r], 2 + k) for r in range(N)])
    cls.append(ys)
S = Solver(name="cd15", bootstrap_with=cls)
rng = random.Random(3)
seeds = []
code = "abcdefghij"
for row5 in (['abKdc', 'fhcjK', 'KeKgf', 'gKdKj', 'eKbiK'],):   # POS(5) model (logs/pos5.log)
    seeds.append([[E_ if ch == "." else K_ if ch == "K" else 2 + code.index(ch) for ch in row]
                  for row in row5])
S = Solver(name="cd15", bootstrap_with=cls)
agree = tot = npos = 0
for it in range(int(sys.argv[1])):
    if it % 2 == 0:
        pat = [list(row) for row in seeds[rng.randrange(len(seeds))]]
        for _ in range(rng.randint(0, 2)):
            pat[rng.randrange(N)][rng.randrange(N)] = rng.choice(range(12))
        brute_input = pat
    else:
        pat = None
    if pat is None:
      pat = [[K_] * N for _ in range(N)]
      cells = [(r, c) for r in range(N) for c in range(N)]
      rng.shuffle(cells)
      labs = [l for l in range(2, 12) for _ in range(rng.choice([1, 2]))] + [E_] * rng.randint(0, 3)
      for (r, c), l in zip(cells, labs):
        pat[r][c] = l
    brute = all(any(all(pat[r][s[r]] == K_ or pat[r][s[r]] - 2 in T for r in range(N)) and
                    set(pat[r][s[r]] - 2 for r in range(N) if pat[r][s[r]] != K_) == set(T)
                    for s in perms) for T in ck.MATCHINGS + ck.TRIANGLES)
    got = S.solve(assumptions=[X(r, c, pat[r][c]) for r in range(N) for c in range(N)])
    agree += brute == got
    npos += brute
    tot += 1
print("positive encoding: %d/%d agree (%d patterns satisfy all 25)" % (agree, tot, npos))
