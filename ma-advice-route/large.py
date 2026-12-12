#!/usr/bin/env python3
"""Exact small checks for the large-output addendum of project 126.

Part 1.  Guessing a table from an avoider.  W is a uniform N-bit string, G = Enc(W) a table of
D entries of m bits (Enc arbitrary), and the avoider answers each entry with a uniform value
different from the true one.  A strategy reads Q entries and guesses W.  Claim: the success
probability of the best strategy is exactly T * 2^-N * (2^m - 1)^-Q, T = the number of answer
patterns consistent with some W, hence at most 2^-N * (2^m / (2^m - 1))^Q.  Checked by full
enumeration of (W, answers) with the best (maximum-posterior) guess.
Part 2.  Pairs (m = 2).  W on a universe of size U; an avoider f gives for each unordered
pair a 2-bit vector different from (W(x), W(y)).  Rule with a labelled advice set A: on input
x, if x is in A use its label; else if for some a in A the excluded a-coordinate equals W(a),
output the complement of the excluded x-coordinate (certain); else output the majority of
those complements over A.  Claim (skew-symmetric game argument): some advice set of size
O(log U) makes the rule correct on every x.  Checked: the least such size, by exhaustive
search, for random and structured avoiders."""
import itertools, random
from fractions import Fraction as Fr

print("Part 1")
random.seed(1)
for N, D, m in ((2, 2, 1), (3, 3, 1), (3, 2, 2), (4, 3, 2), (3, 4, 1), (2, 2, 3)):
    K = 1 << m
    for trial in range(3):
        Enc = {w: tuple(random.randrange(K) for _ in range(D)) for w in itertools.product((0, 1), repeat=N)}
        for Q in range(1, D + 1):              # read the first Q entries
            best = {}
            for w, g in Enc.items():
                for ans in itertools.product(range(K), repeat=Q):
                    if all(ans[i] != g[i] for i in range(Q)):
                        best.setdefault(ans, {}).setdefault(w, 0)
                        best[ans][w] += 1
            tot = (1 << N) * (K - 1) ** Q
            succ = Fr(sum(max(c.values()) for c in best.values()), tot)
            assert succ == Fr(len(best), tot)
            assert succ <= Fr(K, K - 1) ** Q / (1 << N)
    print(f"  N = {N}, D = {D}, m = {m}: success = (consistent patterns) / (2^N (2^m-1)^Q) "
          f"<= 2^-N (2^m/(2^m-1))^Q for every Q, three random encodings")

print("Part 2")
def least_advice(U, W, f, cap):
    def rule(A, x):
        if x in A: return W[x]
        votes = []
        for a in A:
            b = f[(min(x, a), max(x, a))]
            bx, ba = (b[0], b[1]) if x < a else (b[1], b[0])
            if ba == W[a]: return 1 - bx
            votes.append(1 - bx)
        ones = sum(votes)
        if 2 * ones == len(votes): return None
        return 1 if 2 * ones > len(votes) else 0
    for r in range(0, cap + 1):
        for A in itertools.combinations(range(U), r):
            if all(rule(A, x) == W[x] for x in range(U)): return r
    return None
random.seed(4); worst = {}
for U in (6, 8, 10, 12):
    for kind in ("random", "cycle", "all-one-wrong", "both-wrong"):
        mx = 0
        for trial in range(12):
            W = [random.randrange(2) for _ in range(U)]
            f = {}
            for x in range(U):
                for y in range(x + 1, U):
                    t = (W[x], W[y])
                    opts = [(t[0], 1 - t[1]), (1 - t[0], t[1]), (1 - t[0], 1 - t[1])]
                    if kind == "random": b = random.choice(opts)
                    elif kind == "cycle": b = opts[0] if (y - x) % U == 1 or (x == 0 and y == U - 1) else opts[2]
                    elif kind == "all-one-wrong": b = random.choice(opts[:2])
                    else: b = opts[2]
                    f[(x, y)] = b
            r = least_advice(U, W, f, 6)
            assert r is not None
            mx = max(mx, r)
        worst[(U, kind)] = mx
    print(f"  U = {U}: least advice size making the rule correct everywhere, worst over 12 trials: "
          + ", ".join(f"{k} {worst[(U, k)]}" for k in ("random", "cycle", "all-one-wrong", "both-wrong")))
