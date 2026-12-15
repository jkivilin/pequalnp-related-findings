#!/usr/bin/env python3
"""Sanity test: for random patterns, whenever a star restriction is formally
zero (alg_check.star_equations returns no nonzero coefficient), the FN2
partner property holds for that star (brute force)."""
import itertools, random, sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import checker as ck
import alg_check as ac
E_, K_ = 0, 1
perms = list(itertools.permutations(range(5)))
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
n_fz = n_ok = n_tr = 0
for it in range(int(sys.argv[1])):
    v = rng.randrange(5)
    sv = sorted(2 + k for k in ck.STARS[v])
    base = [rng.choice([E_, K_, E_] + sv + [2 + k for k in range(10)]) for c in range(5)]
    pat = [[(base[c] if rng.random() < 0.7 else rng.choice([E_, K_] + sv)) for c in range(5)]
           for r in range(5)]
    _, _, eqs = ac.star_equations(pat, stars=[v])
    ins = [s for s in perms if all(pat[r][s[r]] == K_ or pat[r][s[r]] in sv for r in range(5))]
    n_tr += bool(ins)
    if eqs:
        continue
    n_fz += 1
    ok = True
    for s in ins:
        m1 = sorted(pat[r][s[r]] for r in range(5) if pat[r][s[r]] != K_)
        if not any(t != s and ck.perm_sign(t) != ck.perm_sign(s)
                   and sorted(pat[r][t[r]] for r in range(5) if pat[r][t[r]] != K_) == m1
                   and not any(s[r] != t[r] and (pat[r][s[r]] == K_ or pat[r][t[r]] == K_)
                               for r in range(5)) for t in ins):
            ok = False
    n_ok += ok
print("patterns with transversals: %d; formally zero stars: %d; FN2 holds on %d of them"
      % (n_tr, n_fz, n_ok))
assert n_ok == n_fz
