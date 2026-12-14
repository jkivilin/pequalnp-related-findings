"""Sample the dual description: U = span of vectors with per-block component a subset of the 4 non-G
points (mod complement); W = annihilator of U inside V (so W is as large as possible for that U).
Valid iff every nonzero u in U has a nonzero even component. Reports least closure degree D."""
import sys, functools, random, itertools
from collections import Counter
import f2, closure as cl
from xl import closure_D
from xl_n import VALS


def norm(c):  # subset of 4 points mod complement -> canonical 3-bit class (drop point 3)
    return (c ^ 0xF if c & 8 else c) & 7


def u_valid(Ugens, n):
    elems = [[0] * n]
    for g in Ugens:
        elems += [[norm(a ^ b) for a, b in zip(e, g)] for e in elems]
    for e in elems[1:]:
        if all(x == 0 for x in e):
            return False  # dependent generators
        if not any(x != 0 and bin(x).count("1") % 2 == 0 for x in e):
            return False
    return True


def annihilator(Ugens, n):
    # unknown g: 3n bits (a,b,c per block). equation per u: sum_i sum_{p in u_i} g_i(p) = 0
    eqs = []
    for u in Ugens:
        e = 0
        for i, c in enumerate(u):
            for p in range(4):
                if (c >> p) & 1:
                    # g_i(p) as linear form in (a,b,c): VALS rows
                    form = [0b111, 0b011, 0b101, 0b001][p]
                    e ^= form << (3 * i)
        eqs.append(e)
    return f2.nullspace(eqs, 3 * n)


if __name__ == "__main__":
    n = int(sys.argv[1]); trials = int(sys.argv[2]); Dmax = int(sys.argv[3]); seed = int(sys.argv[4])
    dmax = int(sys.argv[5])
    N, nm, pmul, gens, deg_le2, affine, evalp = cl.setup(n)
    rng = random.Random(seed)
    hist = Counter()
    worst = 0
    for _ in range(trials):
        d = rng.randint(2, dmax)
        Ugens = [[norm(rng.randrange(16)) for _ in range(n)] for _ in range(d)]
        if not u_valid(Ugens, n):
            continue
        key = annihilator(Ugens, n)
        W = [functools.reduce(lambda a, b: a ^ b, [gens[k] for k in range(3 * n) if (v >> k) & 1], 0) for v in key]
        need = None
        for D in range(3, Dmax + 1):
            if len(closure_D(W, D, n, nm, 3 * n)) == 3 * n:
                need = D
                break
        hist[(d, need)] += 1
        if (need or 99) > worst:
            worst = need or 99
            print("new worst:", need, "dimU", d, Ugens, flush=True)
    print("histogram (dimU, least D or None):")
    for k in sorted(hist, key=lambda t: (t[0], t[1] or 99)):
        print(" ", k, hist[k])
