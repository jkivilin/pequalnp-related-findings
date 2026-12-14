#!/usr/bin/env python3
"""Project 270 rung 35, card 487d190b7c8f (self-contained; python3 -I dyadic.py).
Check of two claims in the latest reply on the card.
(1) Dyadic decomposition of a halfspace on lifted points: p' in {0,1}^(2D) of weight exactly D, weights a'_j with
    0 <= a'_j < 2^B, threshold b' > 0.  Claim:  <a', p'> >= b'  iff  there are r < B and delta < D with
    sum_j floor(a'_j / 2^r) p'_j == ceil(b' / 2^r) + delta.
    Exhaustive for (D, B) = (1,1..4), (2,1..3); random for (3,3), (3,4), (4,4).  Also: is width D needed
    (does delta < D - 1 fail somewhere)?
(2) Equality collapse: K equalities <a_t, p> = b_t hold for all t iff -sum_t (<a_t,p> - b_t)^2 >= 0; trivially true,
    spot-checked on random data."""
import itertools, random
def holds(ap, pp, b, D, B, width):
    for r in range(B):
        s = sum((a >> r) for a, x in zip(ap, pp) if x)
        t = -((-b) >> r)                       # ceil(b / 2^r)
        if t <= s <= t + width - 1: return True
    return False
def lifted(D):
    return [pp for pp in itertools.product((0, 1), repeat=2 * D) if sum(pp) == D]
bad = 0; cnt = 0; needD = {}
for D, B, mode in ((1, 1, "all"), (1, 2, "all"), (1, 3, "all"), (1, 4, "all"), (2, 1, "all"), (2, 2, "all"), (2, 3, "all"),
                   (3, 3, "rand"), (3, 4, "rand"), (4, 4, "rand")):
    pts = lifted(D); rng = random.Random(D * 10 + B)
    if mode == "all": gen = itertools.product(range(1 << B), repeat=2 * D)
    else: gen = (tuple(rng.randrange(1 << B) for _ in range(2 * D)) for _ in range(20000))
    short = False
    for ap in gen:
        for pp in pts:
            v = sum(a for a, x in zip(ap, pp) if x)
            for b in range(1, D * (1 << B) + 2):
                cnt += 1
                if (v >= b) != holds(ap, pp, b, D, B, D): bad += 1
                if D >= 2 and not short and (v >= b) and not holds(ap, pp, b, D, B, D - 1): short = True
    needD[(D, B)] = short
print(f"(1) {cnt} cases: mismatches {bad}; width D-1 insufficient somewhere (D >= 2): {{(D,B): v for (D,B), v in needD.items() if D >= 2}}".replace("{(D,B): v for (D,B), v in needD.items() if D >= 2}", str({k: v for k, v in needD.items() if k[0] >= 2})))
rng = random.Random(1); bad2 = 0
for _ in range(20000):
    D = rng.randint(1, 5); K = rng.randint(1, 4)
    p = [rng.randint(0, 1) for _ in range(D)]
    A = [[rng.randint(-3, 3) for _ in range(D)] for _ in range(K)]
    b = [sum(a * x for a, x in zip(row, p)) + rng.choice((0, 0, 1, -1)) for row in A]
    all_eq = all(sum(a * x for a, x in zip(row, p)) == bb for row, bb in zip(A, b))
    one = -sum((sum(a * x for a, x in zip(row, p)) - bb) ** 2 for row, bb in zip(A, b)) >= 0
    bad2 += all_eq != one
print(f"(2) 20000 random systems: mismatches {bad2}")
